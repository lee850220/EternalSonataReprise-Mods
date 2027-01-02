// font_override - Runtime in-game font override plugin for Eternal Sonata: Reprise
// When enabled, scans fonts/ for .ttf/.otf/.ttc, synthesizes p1.fnt / p1_g.fnt
// with per-glyph fallback, caches under user_data_root/cache/font_override/<hash>/,
// and mounts it at the top of the VFS overlay. Disabled = zero effect.

#include <rex/system/mod_plugin.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include <rex/filesystem/devices/host_path_device.h>
#include <rex/filesystem/devices/host_path_entry.h>
#include <rex/filesystem/devices/null_device.h>
#include <rex/filesystem/vfs.h>
#include <rex/logging.h>
#include <rex/runtime.h>

#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#endif
#define STBTT_STATIC
#define STB_TRUETYPE_IMPLEMENTATION
#include <imstb_truetype.h>
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

namespace {

struct FontOverrideStats {
  size_t total_mapped = 0;
  size_t replaced = 0;
  size_t fallback_missing = 0;
};

uint16_t ReadBe16(const uint8_t* p) {
  return uint16_t((uint16_t(p[0]) << 8) | uint16_t(p[1]));
}

uint32_t ReadBe32(const uint8_t* p) {
  return (uint32_t(p[0]) << 24) | (uint32_t(p[1]) << 16) |
         (uint32_t(p[2]) << 8) | uint32_t(p[3]);
}

void WriteBe16(std::vector<uint8_t>& dst, uint16_t v) {
  dst.push_back(uint8_t((v >> 8) & 0xFF));
  dst.push_back(uint8_t(v & 0xFF));
}

void WriteBe32(std::vector<uint8_t>& dst, uint32_t v) {
  dst.push_back(uint8_t((v >> 24) & 0xFF));
  dst.push_back(uint8_t((v >> 16) & 0xFF));
  dst.push_back(uint8_t((v >> 8) & 0xFF));
  dst.push_back(uint8_t(v & 0xFF));
}

void PatchBe32(std::vector<uint8_t>& dst, size_t off, uint32_t v) {
  dst[off + 0] = uint8_t((v >> 24) & 0xFF);
  dst[off + 1] = uint8_t((v >> 16) & 0xFF);
  dst[off + 2] = uint8_t((v >> 8) & 0xFF);
  dst[off + 3] = uint8_t(v & 0xFF);
}

std::string ToLowerAscii(std::string s) {
  for (char& c : s) c = char(std::tolower(static_cast<unsigned char>(c)));
  return s;
}

bool HasFontExtension(const std::filesystem::path& path) {
  const std::string ext = ToLowerAscii(path.extension().string());
  return ext == ".ttf" || ext == ".otf" || ext == ".ttc";
}

bool ReadFileBytes(const std::filesystem::path& path, std::vector<uint8_t>& out) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f) return false;
  const std::streamsize sz = f.tellg();
  if (sz <= 0) return false;
  out.resize(static_cast<size_t>(sz));
  f.seekg(0, std::ios::beg);
  return bool(f.read(reinterpret_cast<char*>(out.data()), sz));
}

bool IsCjkCodepoint(uint32_t cp) {
  return (cp >= 0x4E00 && cp <= 0x9FFF) || (cp >= 0x3400 && cp <= 0x4DBF) ||
         (cp >= 0xF900 && cp <= 0xFAFF);
}

bool RenderGlyphRecord(const stbtt_fontinfo& info, float scale, int glyph,
                       uint32_t codepoint, std::vector<uint8_t>& out_rec) {
  constexpr int kCanvasW = 49;
  constexpr int kCanvasH = 48;
  int ix0 = 0, iy0 = 0, ix1 = 0, iy1 = 0;
  stbtt_GetGlyphBitmapBox(&info, glyph, scale, scale, &ix0, &iy0, &ix1, &iy1);
  const int bw = ix1 - ix0;
  const int bh = iy1 - iy0;
  if (bw <= 0 || bh <= 0) return false;
  std::vector<uint8_t> bmp(size_t(bw) * size_t(bh), 0);
  stbtt_MakeGlyphBitmap(&info, bmp.data(), bw, bh, bw, scale, scale, glyph);
  std::array<uint8_t, kCanvasW * kCanvasH> canvas{};
  const int dst_x0 = (kCanvasW - bw) / 2;
  const int dst_y0 = (kCanvasH - bh) / 2;
  for (int y = 0; y < bh; ++y) {
    const int cy = dst_y0 + y;
    if (cy < 0 || cy >= kCanvasH) continue;
    for (int x = 0; x < bw; ++x) {
      const int cx = dst_x0 + x;
      if (cx < 0 || cx >= kCanvasW) continue;
      canvas[size_t(cy) * kCanvasW + size_t(cx)] = bmp[size_t(y) * size_t(bw) + size_t(x)];
    }
  }
  int l = kCanvasW, t = kCanvasH, r = 0, b = 0;
  for (int y = 0; y < kCanvasH; ++y) {
    for (int x = 0; x < kCanvasW; ++x) {
      if (canvas[size_t(y) * kCanvasW + size_t(x)] != 0) {
        l = std::min(l, x); t = std::min(t, y);
        r = std::max(r, x + 1); b = std::max(b, y + 1);
      }
    }
  }
  if (l >= r || t >= b) return false;
  int left = 0, top = t, w = 0, h = b - t;
  std::vector<uint8_t> crop;
  if (IsCjkCodepoint(codepoint)) {
    const int gw = r - l;
    if (gw > 42) {
      const int x0 = std::max(0, (l + r) / 2 - 21);
      const int x1 = std::min(kCanvasW, x0 + 42);
      w = x1 - x0;
      crop.assign(size_t(w) * size_t(h), 0);
      for (int y = 0; y < h; ++y)
        for (int x = 0; x < w; ++x)
          crop[size_t(y) * size_t(w) + size_t(x)] = canvas[size_t(t + y) * kCanvasW + size_t(x0 + x)];
    } else {
      w = 42;
      crop.assign(size_t(w) * size_t(h), 0);
      const int pad_x = (42 - gw) / 2;
      for (int y = 0; y < h; ++y)
        for (int x = 0; x < gw; ++x)
          crop[size_t(y) * size_t(w) + size_t(pad_x + x)] = canvas[size_t(t + y) * kCanvasW + size_t(l + x)];
    }
    left = 3;
  } else {
    if (r - l < 5) {
      const int d = 5 - (r - l);
      l = std::max(0, l - d / 2);
      r = std::min(kCanvasW, l + 5);
      l = std::max(0, r - 5);
    }
    left = l; w = r - l;
    crop.assign(size_t(w) * size_t(h), 0);
    for (int y = 0; y < h; ++y)
      for (int x = 0; x < w; ++x)
        crop[size_t(y) * size_t(w) + size_t(x)] = canvas[size_t(t + y) * kCanvasW + size_t(l + x)];
  }
  if (w < 1 || w > kCanvasW || h < 1 || h > kCanvasH) return false;
  const int row_bytes = (w * 2 + 7) / 8;
  out_rec.clear();
  out_rec.reserve(4 + size_t(row_bytes) * size_t(h));
  out_rec.push_back(uint8_t(left));
  out_rec.push_back(uint8_t(top));
  out_rec.push_back(uint8_t(w - 1));
  out_rec.push_back(uint8_t(h));
  for (int y = 0; y < h; ++y) {
    const size_t row_off = out_rec.size();
    out_rec.resize(row_off + size_t(row_bytes), 0);
    for (int x = 0; x < w; ++x) {
      const uint8_t v = crop[size_t(y) * size_t(w) + size_t(x)];
      const uint8_t q = (v >= 208) ? 3 : ((v >= 120) ? 2 : ((v >= 32) ? 1 : 0));
      if (q) {
        const int bit = x * 2;
        out_rec[row_off + size_t(bit / 8)] |= uint8_t(q << (6 - (bit % 8)));
      }
    }
  }
  return true;
}

bool IsValidFontFile(const std::filesystem::path& path) {
  std::error_code ec;
  if (!std::filesystem::is_regular_file(path, ec)) return false;
  const auto sz = std::filesystem::file_size(path, ec);
  if (ec || sz < 12) return false;
  std::ifstream f(path, std::ios::binary);
  if (!f) return false;
  uint8_t hdr[4] = {};
  if (!f.read(reinterpret_cast<char*>(hdr), 4)) return false;
  const bool is_ttf = (hdr[0] == 0x00 && hdr[1] == 0x01 && hdr[2] == 0x00 && hdr[3] == 0x00);
  const bool is_otf = (std::memcmp(hdr, "OTTO", 4) == 0);
  const bool is_true = (std::memcmp(hdr, "true", 4) == 0);
  const bool is_ttc = (std::memcmp(hdr, "ttcf", 4) == 0);
  return is_ttf || is_otf || is_true || is_ttc;
}

bool LoadFontCharmapTsv(const std::filesystem::path& path,
                        std::vector<std::pair<uint16_t, uint32_t>>& out_pairs) {
  out_pairs.clear();
  std::ifstream in(path);
  if (!in) return false;
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == '#') continue;
    if (!line.empty() && line.back() == '\r') line.pop_back();
    const auto tab = line.find('\t');
    if (tab == std::string::npos) continue;
    std::string c0 = line.substr(0, tab);
    std::string c1 = line.substr(tab + 1);
    const auto tab2 = c1.find('\t');
    if (tab2 != std::string::npos) c1.resize(tab2);
    char* e0 = nullptr;
    char* e1 = nullptr;
    unsigned long code = std::strtoul(c0.c_str(), &e0, 16);
    unsigned long cp = std::strtoul(c1.c_str(), &e1, 16);
    if (e0 != c0.c_str() && *e0 == '\0' && e1 != c1.c_str() && *e1 == '\0' && code <= 0xFFFF && cp > 0) {
      out_pairs.emplace_back(uint16_t(code), uint32_t(cp));
    }
  }
  return !out_pairs.empty();
}

bool ApplyFontOverrideToFnt(const std::vector<uint8_t>& base_fnt,
                            const std::filesystem::path& font_path,
                            const std::vector<std::pair<uint16_t, uint32_t>>& charmap,
                            float pixel_height,
                            std::vector<uint8_t>& out_fnt,
                            FontOverrideStats* stats,
                            std::string* error) {
  if (stats) *stats = {};
  if (base_fnt.size() < 32 || std::memcmp(base_fnt.data(), "FONT", 4) != 0) {
    if (error) *error = "invalid base .fnt header";
    return false;
  }
  size_t mbc_pos = std::string::npos;
  for (size_t i = 20; i + 12 <= base_fnt.size(); ++i) {
    if (std::memcmp(base_fnt.data() + i, "MBC ", 4) == 0) { mbc_pos = i; break; }
  }
  if (mbc_pos == std::string::npos || mbc_pos + 12 > base_fnt.size()) {
    if (error) *error = "MBC chunk not found";
    return false;
  }
  const uint32_t mbc_size = ReadBe32(base_fnt.data() + mbc_pos + 4);
  const uint32_t count = ReadBe32(base_fnt.data() + mbc_pos + 8);
  const size_t tabl_pos = mbc_pos + 12;
  if (mbc_pos + mbc_size != base_fnt.size() || tabl_pos + 8 > base_fnt.size() ||
      std::memcmp(base_fnt.data() + tabl_pos, "TABL", 4) != 0) {
    if (error) *error = "invalid TABL chunk";
    return false;
  }
  const uint32_t tabl_size = ReadBe32(base_fnt.data() + tabl_pos + 4);
  const size_t data_pos = tabl_pos + tabl_size;
  if (tabl_pos + 8 + size_t(count) * 2 > data_pos || data_pos + 8 > base_fnt.size() ||
      std::memcmp(base_fnt.data() + data_pos, "DATA", 4) != 0) {
    if (error) *error = "invalid DATA chunk";
    return false;
  }
  const uint32_t data_size = ReadBe32(base_fnt.data() + data_pos + 4);
  if (data_pos + data_size != base_fnt.size() || data_pos + 8 + size_t(count) * 4 > base_fnt.size()) {
    if (error) *error = "truncated DATA chunk";
    return false;
  }
  std::vector<uint8_t> font_bytes;
  if (!ReadFileBytes(font_path, font_bytes)) {
    if (error) *error = "failed to read font file";
    return false;
  }
  const int font_offset = stbtt_GetFontOffsetForIndex(font_bytes.data(), 0);
  if (font_offset < 0) {
    if (error) *error = "invalid TTF/OTF/TTC font offset";
    return false;
  }
  stbtt_fontinfo info{};
  if (!stbtt_InitFont(&info, font_bytes.data(), font_offset)) {
    if (error) *error = "stbtt_InitFont failed";
    return false;
  }
  const float scale = stbtt_ScaleForPixelHeight(&info, pixel_height);
  std::unordered_map<uint16_t, uint32_t> code_to_cp;
  code_to_cp.reserve(charmap.size());
  for (const auto& kv : charmap) code_to_cp[kv.first] = kv.second;
  std::vector<uint16_t> codes(count);
  std::vector<uint32_t> offsets(count);
  for (uint32_t i = 0; i < count; ++i) {
    codes[i] = ReadBe16(base_fnt.data() + tabl_pos + 8 + size_t(i) * 2);
    offsets[i] = ReadBe32(base_fnt.data() + data_pos + 8 + size_t(i) * 4);
  }
  std::vector<std::vector<uint8_t>> glyphs(count);
  for (uint32_t i = 0; i < count; ++i) {
    const size_t s = offsets[i];
    const size_t e = (i + 1 < count) ? offsets[i + 1] : (base_fnt.size() - data_pos);
    if (s > e || data_pos + e > base_fnt.size()) {
      if (error) *error = "corrupt glyph offset table";
      return false;
    }
    glyphs[i].assign(base_fnt.begin() + ptrdiff_t(data_pos + s),
                     base_fnt.begin() + ptrdiff_t(data_pos + e));
    auto it = code_to_cp.find(codes[i]);
    if (it == code_to_cp.end()) continue;
    if (stats) stats->total_mapped++;
    const uint32_t cp = it->second;
    const int glyph_idx = stbtt_FindGlyphIndex(&info, static_cast<int>(cp));
    if (glyph_idx == 0) {
      if (stats) stats->fallback_missing++;
      continue;
    }
    std::vector<uint8_t> rendered;
    if (RenderGlyphRecord(info, scale, glyph_idx, cp, rendered)) {
      glyphs[i] = std::move(rendered);
      if (stats) stats->replaced++;
    } else {
      if (stats) stats->fallback_missing++;
    }
  }
  std::vector<uint8_t> tabl;
  tabl.reserve(8 + size_t(count) * 2 + 4);
  tabl.insert(tabl.end(), {84, 65, 66, 76});
  WriteBe32(tabl, 0);
  for (uint16_t c : codes) WriteBe16(tabl, c);
  while (tabl.size() % 4 != 0) tabl.push_back(0);
  PatchBe32(tabl, 4, uint32_t(tabl.size()));
  std::vector<uint32_t> new_offsets(count);
  uint32_t cursor = 8u + count * 4u;
  size_t blob_bytes = 0;
  for (uint32_t i = 0; i < count; ++i) {
    new_offsets[i] = cursor;
    cursor += uint32_t(glyphs[i].size());
    blob_bytes += glyphs[i].size();
  }
  const size_t raw_total = mbc_pos + 12 + tabl.size() + 8 + size_t(count) * 4 + blob_bytes;
  size_t dp_pad = (base_fnt.size() > raw_total) ? (base_fnt.size() - raw_total) : 0;
  dp_pad += (4 - ((raw_total + dp_pad) % 4)) % 4;
  std::vector<uint8_t> dat;
  dat.reserve(8 + size_t(count) * 4 + blob_bytes + dp_pad);
  dat.insert(dat.end(), {68, 65, 84, 65});
  WriteBe32(dat, 0);
  for (uint32_t off : new_offsets) WriteBe32(dat, off);
  for (const auto& g : glyphs) dat.insert(dat.end(), g.begin(), g.end());
  dat.insert(dat.end(), dp_pad, 0);
  PatchBe32(dat, 4, uint32_t(dat.size()));
  const uint32_t new_mbc_size = uint32_t(12 + tabl.size() + dat.size());
  out_fnt.clear();
  out_fnt.reserve(mbc_pos + new_mbc_size);
  out_fnt.insert(out_fnt.end(), base_fnt.begin(), base_fnt.begin() + ptrdiff_t(mbc_pos));
  out_fnt.insert(out_fnt.end(), {77, 66, 67, 32});
  WriteBe32(out_fnt, new_mbc_size);
  WriteBe32(out_fnt, count);
  out_fnt.insert(out_fnt.end(), tabl.begin(), tabl.end());
  out_fnt.insert(out_fnt.end(), dat.begin(), dat.end());
  PatchBe32(out_fnt, 4, uint32_t(out_fnt.size()));
  return (out_fnt.size() % 4 == 0);
}


struct FontOverrideSelection {
  std::filesystem::path regular_font;
  std::filesystem::path bold_font;
  std::filesystem::path charmap_path;
};

void HashBytes(uint64_t& h, const void* data, size_t n) {
  const auto* p = static_cast<const uint8_t*>(data);
  for (size_t i = 0; i < n; ++i) { h ^= uint64_t(p[i]); h *= 1099511628211ULL; }
}

void HashString(uint64_t& h, std::string_view s) {
  HashBytes(h, s.data(), s.size());
  uint8_t sep = 0;
  HashBytes(h, &sep, 1);
}

void HashFileMeta(uint64_t& h, const std::filesystem::path& p) {
  HashString(h, p.string());
  std::error_code ec;
  uint64_t sz = std::filesystem::file_size(p, ec);
  if (ec) sz = 0;
  ec.clear();
  auto wt = std::filesystem::last_write_time(p, ec);
  int64_t ticks = ec ? 0 : int64_t(wt.time_since_epoch().count());
  HashBytes(h, &sz, sizeof(sz));
  HashBytes(h, &ticks, sizeof(ticks));
}

bool FindFontsInDir(const std::filesystem::path& fonts_dir,
                    std::filesystem::path& out_regular,
                    std::filesystem::path& out_bold) {
  std::error_code ec;
  if (!std::filesystem::is_directory(fonts_dir, ec)) return false;
  std::vector<std::filesystem::path> candidates;
  for (const auto& entry : std::filesystem::directory_iterator(fonts_dir, ec)) {
    if (ec) break;
    if (!entry.is_regular_file(ec)) continue;
    if (HasFontExtension(entry.path()) && IsValidFontFile(entry.path())) {
      candidates.push_back(entry.path());
    }
  }
  if (candidates.empty()) return false;
  std::sort(candidates.begin(), candidates.end());
  std::filesystem::path regular, bold;
  for (const auto& p : candidates) {
    const std::string stem = ToLowerAscii(p.stem().string());
    if (stem.find("bold") != std::string::npos) { if (bold.empty()) bold = p; }
    else { if (regular.empty()) regular = p; }
  }
  if (regular.empty()) regular = candidates.front();
  out_regular = regular;
  out_bold = bold.empty() ? regular : bold;
  return true;
}

std::optional<FontOverrideSelection> DiscoverFontOverride(
    const rex::Runtime* runtime, const std::filesystem::path& self_root) {
  FontOverrideSelection sel;
  const auto mods = runtime->EnabledModsInfo();
  bool found_font = !self_root.empty() && FindFontsInDir(self_root / "fonts", sel.regular_font, sel.bold_font);
  if (!found_font) {
    for (const auto& m : mods) {
      if (m.mod_root.empty() || m.mod_root == self_root) continue;
      if (FindFontsInDir(m.mod_root / "fonts", sel.regular_font, sel.bold_font)) { found_font = true; break; }
    }
  }
  if (!found_font) return std::nullopt;
  std::error_code ec;
  if (!self_root.empty() && std::filesystem::is_regular_file(self_root / "assets" / "font_charmap.tsv", ec)) {
    sel.charmap_path = self_root / "assets" / "font_charmap.tsv";
  }
  if (sel.charmap_path.empty()) {
    for (const auto& m : mods) {
      ec.clear();
      const auto cm = m.mod_root / "assets" / "font_charmap.tsv";
      if (std::filesystem::is_regular_file(cm, ec)) { sel.charmap_path = cm; break; }
    }
  }
  return sel;
}

std::filesystem::path ResolveGuestHostPath(rex::Runtime* runtime, const char* guest_rel) {
  if (auto* vfs = runtime->file_system()) {
    if (auto* entry = vfs->ResolvePath(std::string("game:\\") + guest_rel)) {
      auto* hpe = static_cast<rex::filesystem::HostPathEntry*>(entry);
      std::error_code ec;
      if (hpe && !hpe->host_path().empty() && std::filesystem::is_regular_file(hpe->host_path(), ec)) {
        return hpe->host_path();
      }
    }
  }
  std::error_code ec;
  for (const auto& root : runtime->ModOverlayRoots("game")) {
    const auto p = root / guest_rel;
    if (std::filesystem::is_regular_file(p, ec)) return p;
  }
  const auto p = runtime->game_data_root() / guest_rel;
  if (std::filesystem::is_regular_file(p, ec)) return p;
  return {};
}

std::string NormalizeTocPath(std::string_view p) {
  std::string out(p);
  for (char& c : out) {
    if (c == '\\') c = '/';
    else c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
  }
  while (!out.empty() && out.front() == '/') out.erase(out.begin());
  return out;
}

bool PatchVmtocStoredSizes(const std::filesystem::path& base_vmtoc,
                           const std::filesystem::path& out_vmtoc,
                           const std::vector<std::pair<std::string, uint32_t>>& updates) {
  std::vector<uint8_t> raw;
  if (!ReadFileBytes(base_vmtoc, raw) || raw.empty() || raw.size() % 48 != 0) return false;
  const size_t count = raw.size() / 48;
  for (const auto& [name, new_size] : updates) {
    const std::string target = NormalizeTocPath(name);
    for (size_t i = 0; i < count; ++i) {
      uint8_t* rec = raw.data() + i * 48;
      size_t len = 0;
      while (len < 32 && rec[len] != 0) ++len;
      if (NormalizeTocPath(std::string_view(reinterpret_cast<const char*>(rec), len)) == target) {
        rec[32] = uint8_t((new_size >> 24) & 0xFF);
        rec[33] = uint8_t((new_size >> 16) & 0xFF);
        rec[34] = uint8_t((new_size >> 8) & 0xFF);
        rec[35] = uint8_t(new_size & 0xFF);
        rec[36] = 0;
        break;
      }
    }
  }
  std::ofstream out(out_vmtoc, std::ios::binary | std::ios::trunc);
  if (!out) return false;
  out.write(reinterpret_cast<const char*>(raw.data()), std::streamsize(raw.size()));
  return out.good();
}

bool WriteBytesAtomic(const std::filesystem::path& dst, const std::vector<uint8_t>& data) {
  std::error_code ec;
  std::filesystem::create_directories(dst.parent_path(), ec);
  const auto tmp = dst.string() + ".tmp";
  {
    std::ofstream out(tmp, std::ios::binary | std::ios::trunc);
    if (!out) return false;
    out.write(reinterpret_cast<const char*>(data.data()), std::streamsize(data.size()));
    if (!out.good()) return false;
  }
  std::filesystem::rename(tmp, dst, ec);
  if (ec) {
    std::filesystem::remove(dst, ec);
    ec.clear();
    std::filesystem::rename(tmp, dst, ec);
  }
  return !ec;
}

bool RemountWithFontCache(rex::Runtime* runtime,
                          const std::filesystem::path& font_cache_dir,
                          const std::filesystem::path& existing_asset_cache_dir) {
  auto* vfs = runtime->file_system();
  if (!vfs) return false;
  constexpr const char* kPartitionMount = "\\Device\\Harddisk0\\Partition1";
  constexpr const char* kNullMount = "\\Device\\Harddisk0";
  std::vector<std::filesystem::path> roots;
  roots.push_back(font_cache_dir);
  const auto mod_game_roots = runtime->ModOverlayRoots("game");
  if (!existing_asset_cache_dir.empty() &&
      existing_asset_cache_dir != runtime->game_data_root() &&
      existing_asset_cache_dir != font_cache_dir) {
    bool is_mod_root = false;
    for (const auto& r : mod_game_roots) { if (r == existing_asset_cache_dir) { is_mod_root = true; break; } }
    if (!is_mod_root) roots.push_back(existing_asset_cache_dir);
  }
  for (const auto& r : mod_game_roots) roots.push_back(r);
  vfs->UnregisterDevice(kPartitionMount);
  vfs->UnregisterDevice(kNullMount);
  auto device = std::make_unique<rex::filesystem::HostPathDevice>(
      kPartitionMount, runtime->game_data_root(), true);
  device->set_overlay_roots(std::move(roots));
  if (!device->Initialize()) {
    REXLOG_WARN("font_override: failed to initialize HostPathDevice");
    return false;
  }
  vfs->RegisterDevice(std::move(device));
  auto null_device = std::make_unique<rex::filesystem::NullDevice>(
      kNullMount,
      std::initializer_list<std::string>{
          std::string("\\Partition0"), std::string("\\Cache0"), std::string("\\Cache1")});
  if (null_device->Initialize()) vfs->RegisterDevice(std::move(null_device));
  return true;
}

class FontOverrideMod final : public rex::system::IModPlugin {
 public:
  void AttachContext(const rex::system::ModHostContext* ctx) {
    runtime_ = ctx->runtime;
    if (ctx->mod_root && ctx->mod_root[0] != '\0') mod_root_ = std::filesystem::path(ctx->mod_root);
  }
  void OnModuleLaunched() override { ApplyFontOverride(); }

 private:
  void ApplyFontOverride() {
    if (applied_ || !runtime_) return;
    applied_ = true;
    const auto sel = DiscoverFontOverride(runtime_, mod_root_);
    if (!sel) { REXLOG_INFO("font_override: no custom font found in fonts/, keeping default font"); return; }
    if (sel->charmap_path.empty()) {
      REXLOG_WARN("font_override: custom font '{}' found, but no enabled mod provides assets/font_charmap.tsv",
                  sel->regular_font.string());
      return;
    }
    const auto base_p1 = ResolveGuestHostPath(runtime_, "p1.fnt");
    const auto base_p1g = ResolveGuestHostPath(runtime_, "p1_g.fnt");
    const auto base_vmtoc = ResolveGuestHostPath(runtime_, "index.vmtoc");
    if (base_p1.empty() && base_p1g.empty()) {
      REXLOG_WARN("font_override: base p1.fnt / p1_g.fnt not found in VFS");
      return;
    }
    uint64_t key = 14695981039346656037ULL;
    HashString(key, "font_override_v2");
    HashFileMeta(key, sel->regular_font);
    HashFileMeta(key, sel->bold_font);
    HashFileMeta(key, sel->charmap_path);
    if (!base_p1.empty()) HashFileMeta(key, base_p1);
    if (!base_p1g.empty()) HashFileMeta(key, base_p1g);
    if (!base_vmtoc.empty()) HashFileMeta(key, base_vmtoc);
    char hex[17];
    std::snprintf(hex, sizeof(hex), "%016llx", static_cast<unsigned long long>(key));
    const auto cache_dir = runtime_->user_data_root() / "cache" / "font_override" / hex;
    const auto out_p1 = cache_dir / "p1.fnt";
    const auto out_p1g = cache_dir / "p1_g.fnt";
    const auto out_vmtoc = cache_dir / "index.vmtoc";
    std::error_code ec;
    const bool need_p1 = !base_p1.empty();
    const bool need_p1g = !base_p1g.empty();
    const bool need_vmtoc = !base_vmtoc.empty();
    const bool cache_hit =
        (!need_p1 || std::filesystem::is_regular_file(out_p1, ec)) &&
        (!need_p1g || std::filesystem::is_regular_file(out_p1g, ec)) &&
        (!need_vmtoc || std::filesystem::is_regular_file(out_vmtoc, ec));
    if (!cache_hit) {
      std::vector<std::pair<uint16_t, uint32_t>> charmap;
      if (!LoadFontCharmapTsv(sel->charmap_path, charmap) || charmap.empty()) {
        REXLOG_WARN("font_override: failed to parse charmap '{}'", sel->charmap_path.string());
        return;
      }
      std::vector<std::pair<std::string, uint32_t>> toc_updates;
      if (need_p1) {
        std::vector<uint8_t> base_bytes, built;
        FontOverrideStats stats{};
        std::string err;
        if (ReadFileBytes(base_p1, base_bytes) &&
            ApplyFontOverrideToFnt(base_bytes, sel->regular_font, charmap, 42.0f, built, &stats, &err) &&
            WriteBytesAtomic(out_p1, built)) {
          toc_updates.emplace_back("p1.fnt", uint32_t(built.size()));
          REXLOG_INFO("font_override: synthesized p1.fnt ({} bytes) from '{}'", built.size(), sel->regular_font.filename().string());
        } else { REXLOG_WARN("font_override: p1.fnt build failed: {}", err); return; }
      }
      if (need_p1g) {
        std::vector<uint8_t> base_bytes, built;
        FontOverrideStats stats{};
        std::string err;
        if (ReadFileBytes(base_p1g, base_bytes) &&
            ApplyFontOverrideToFnt(base_bytes, sel->bold_font, charmap, 38.0f, built, &stats, &err) &&
            WriteBytesAtomic(out_p1g, built)) {
          toc_updates.emplace_back("p1_g.fnt", uint32_t(built.size()));
          REXLOG_INFO("font_override: synthesized p1_g.fnt ({} bytes) from '{}'", built.size(), sel->bold_font.filename().string());
        } else { REXLOG_WARN("font_override: p1_g.fnt build failed: {}", err); return; }
      }
      if (need_vmtoc && !toc_updates.empty()) {
        if (!PatchVmtocStoredSizes(base_vmtoc, out_vmtoc, toc_updates)) {
          REXLOG_WARN("font_override: failed to patch index.vmtoc");
          return;
        }
      }
    } else {
      REXLOG_INFO("font_override: reusing cached font override '{}'", hex);
    }
    const auto existing_cache_dir = base_vmtoc.empty() ? std::filesystem::path{} : base_vmtoc.parent_path();
    if (RemountWithFontCache(runtime_, cache_dir, existing_cache_dir)) {
      REXLOG_INFO("font_override: active with '{}' (bold: '{}')",
                  sel->regular_font.filename().string(), sel->bold_font.filename().string());
    }
  }
  rex::Runtime* runtime_ = nullptr;
  std::filesystem::path mod_root_;
  bool applied_ = false;
};

}  // namespace

extern "C" REX_MOD_PLUGIN_EXPORT uint32_t rex_mod_abi_version(void) {
  return rex::system::kModPluginAbiVersion;
}

extern "C" REX_MOD_PLUGIN_EXPORT rex::system::IModPlugin* rex_mod_create(
    uint32_t abi_version, const rex::system::ModHostContext* ctx) {
  if (abi_version != rex::system::kModPluginAbiVersion || !ctx) return nullptr;
  auto* mod = new FontOverrideMod();
  mod->AttachContext(ctx);
  return mod;
}
