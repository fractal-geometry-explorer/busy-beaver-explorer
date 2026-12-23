// bvpack.cpp: exact (lossless) packer for the Pascal list machine checkpoints (state.bin / fail.bin of
// startlist.cpp, bitlist.cpp, jump.cpp: a 72-byte counter block, 4 ints, then the bit vectors w, O, s).
//
//   g++ -O2 -fopenmp -o bvpack bvpack.cpp
//   ./bvpack pack   state.bin state.bin.pbv
//   ./bvpack unpack state.bin.pbv state.bin        (byte-identical to the original, checked by a stored hash)
//   ./bvpack test   state.bin                      pack + unpack in memory, compare, print the sizes
//
// Why it shrinks.  (1) Below an even cut the zone has one parity class of positions all zero (the invariant
// jump.cpp's block jumps rest on), so those words are stored as half words.  (2) The frozen word s (and anything
// else that is not half-empty) goes through an adaptive binary arithmetic coder whose context is the previous
// 22 bits; on the real runs s costs about 0.42 bits per letter.  A vector that does not shrink is stored raw, and
// a file that does not parse as a checkpoint is stored whole, so packing never fails and never loses anything.
//
// Layout of the packed file: magic "PBV1", the 88 header bytes, then the vectors in the order s, O, w, then a
// 64-bit FNV-1a hash of the original file.  s is coded in independent segments of 2^25 letters starting at its
// far end, so an unchanged far part of s gives the same packed bytes, which the long-run tool's block store then
// keeps only once.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static const u64 EV = 0x5555555555555555ULL, OD = 0xAAAAAAAAAAAAAAAAULL;
static const int K = 22;                       // context bits
static const u64 SEG = 1ULL << 25;             // letters per independently coded segment

static u64 fnv(const u8 *p, size_t n) { u64 h = 1469598103934665603ULL; for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 1099511628211ULL; } return h; }
#if defined(__BMI2__)
static inline u32 squeeze(u64 x, u64 m) { return (u32)_pext_u64(x, m); }
static inline u64 spread(u32 x, u64 m) { return _pdep_u64(x, m); }
#else
static inline u32 squeeze(u64 x, u64 m) { u32 r = 0; int k = 0; for (int i = 0; i < 64; i++) if ((m >> i) & 1) { r |= (u32)((x >> i) & 1) << k; k++; } return r; }
static inline u64 spread(u32 x, u64 m) { u64 r = 0; int k = 0; for (int i = 0; i < 64; i++) if ((m >> i) & 1) { r |= (u64)((x >> k) & 1) << i; k++; } return r; }
#endif

// ---- adaptive binary arithmetic coder (32-bit range, carry-less), context = last K bits -------------------
struct Model { vector<uint16_t> p; vector<u8> c; Model() : p((size_t)1 << K, 2048), c((size_t)1 << K, 0) {}
  inline int get(u32 ctx) const { return p[ctx]; }
  inline void upd(u32 ctx, int bit) { static const int lim = 60; int n = c[ctx]; int d = ((bit << 12) - (int)p[ctx]);
    // rate 1/(n+1.5), i.e. the running frequency at first, then an exponential average
    int np = (int)p[ctx] + (int)((d * 2) / (2 * n + 3)); if (np < 16) np = 16; if (np > 4080) np = 4080; p[ctx] = (uint16_t)np; if (n < lim) c[ctx] = (u8)(n + 1); } };
static void encSeg(const u64 *w, u64 lo, u64 n, vector<u8> &out) { // letters [lo, lo+n) of the word array w
  Model M; u32 x1 = 0, x2 = 0xffffffffu, ctx = 0; const u32 cm = ((u32)1 << K) - 1; out.clear(); out.reserve(n / 16 + 64);
  for (u64 i = lo; i < lo + n; i++) { int bit = (w[i >> 6] >> (i & 63)) & 1; u32 p = M.get(ctx);
    u32 xm = x1 + (u32)(((u64)(x2 - x1) * p) >> 12); if (bit) x2 = xm; else x1 = xm + 1;
    M.upd(ctx, bit); ctx = ((ctx << 1) | bit) & cm;
    while (((x1 ^ x2) & 0xff000000u) == 0) { out.push_back((u8)(x2 >> 24)); x1 <<= 8; x2 = (x2 << 8) | 255; } }
  for (int k = 0; k < 4; k++) { out.push_back((u8)(x1 >> 24)); x1 <<= 8; } }
static void decSeg(const u8 *in, size_t len, u64 *w, u64 lo, u64 n) {
  Model M; u32 x1 = 0, x2 = 0xffffffffu, x = 0, ctx = 0; const u32 cm = ((u32)1 << K) - 1; size_t pos = 0;
  for (int k = 0; k < 4; k++) x = (x << 8) | (pos < len ? in[pos++] : 0);
  for (u64 i = lo; i < lo + n; i++) { u32 p = M.get(ctx); u32 xm = x1 + (u32)(((u64)(x2 - x1) * p) >> 12); int bit = x <= xm;
    if (bit) x2 = xm; else x1 = xm + 1; M.upd(ctx, bit); ctx = ((ctx << 1) | bit) & cm;
    if (bit) w[i >> 6] |= 1ULL << (i & 63);
    while (((x1 ^ x2) & 0xff000000u) == 0) { x1 <<= 8; x2 = (x2 << 8) | 255; x = (x << 8) | (pos < len ? in[pos++] : 0); } } }

static void put(vector<u8> &o, const void *p, size_t n) { const u8 *q = (const u8 *)p; o.insert(o.end(), q, q + n); }
template <class T> static void putv(vector<u8> &o, T v) { put(o, &v, sizeof v); }
struct Rd { const u8 *p; size_t n, pos = 0; bool bad = false;
  void get(void *d, size_t k) { if (pos + k > n) { bad = true; memset(d, 0, k); return; } memcpy(d, p + pos, k); pos += k; }
  template <class T> T val() { T v; get(&v, sizeof v); return v; } };

// one bit vector: n letters in words w[0 .. ceil(n/64))
static void packVec(vector<u8> &o, const u64 *w, u64 n, bool tryAC) {
  u64 nw = (n + 63) / 64; putv<u64>(o, n);
  // (1) longest prefix of whole words with one parity class empty (the last word of the vector is left to the tail)
  for (int cls = 0; cls < 2; cls++) { u64 zero = cls ? OD : EV, keep = cls ? EV : OD; u64 a = 0; while (a + 1 < nw && !(w[a] & zero)) a++;
    if (a >= 1024 && a * 4 >= nw * 3) { putv<u8>(o, 1); putv<u64>(o, a); putv<u8>(o, (u8)cls); size_t at = o.size(); o.resize(at + a * 4);
      u32 *h = (u32 *)(o.data() + at);
      #pragma omp parallel for schedule(static)
      for (long long i = 0; i < (long long)a; i++) h[i] = squeeze(w[i], keep);
      put(o, w + a, (nw - a) * 8); return; } }
  // (2) arithmetic coding in independent segments
  if (tryAC && n >= 4096) { u64 nseg = (n + SEG - 1) / SEG; vector<vector<u8>> segs(nseg);
    #pragma omp parallel for schedule(dynamic, 1)
    for (long long s = 0; s < (long long)nseg; s++) encSeg(w, (u64)s * SEG, min(SEG, n - (u64)s * SEG), segs[s]);
    u64 tot = 0; for (auto &v : segs) tot += v.size() + 4;
    if (tot < nw * 8 - nw / 4) { putv<u8>(o, 2); putv<u64>(o, SEG); putv<u32>(o, (u32)nseg);
      for (auto &v : segs) { putv<u32>(o, (u32)v.size()); put(o, v.data(), v.size()); } return; } }
  putv<u8>(o, 0); put(o, w, nw * 8); }
static bool unpackVec(Rd &r, vector<u8> &o) { // appends n and the words to o
  u64 n = r.val<u64>(); if (r.bad || n > (1ULL << 44)) return false; u64 nw = (n + 63) / 64; int mode = r.val<u8>();
  putv<u64>(o, n); size_t at = o.size(); o.resize(at + nw * 8, 0); vector<u64> W(nw, 0);
  if (mode == 0) r.get(W.data(), nw * 8);
  else if (mode == 1) { u64 a = r.val<u64>(); int cls = r.val<u8>(); if (r.bad || a > nw) return false; u64 keep = cls ? EV : OD;
    if (r.pos + a * 4 > r.n) return false; const u8 *h = r.p + r.pos; r.pos += a * 4;
    #pragma omp parallel for schedule(static)
    for (long long i = 0; i < (long long)a; i++) { u32 v; memcpy(&v, h + 4 * i, 4); W[i] = spread(v, keep); }
    r.get(W.data() + a, (nw - a) * 8); }
  else if (mode == 2) { u64 seg = r.val<u64>(); u32 nseg = r.val<u32>(); if (r.bad || seg == 0 || (u64)nseg != (n + seg - 1) / seg) return false;
    vector<pair<const u8 *, size_t>> S(nseg); for (u32 s = 0; s < nseg; s++) { u32 len = r.val<u32>(); if (r.bad || r.pos + len > r.n) return false; S[s] = {r.p + r.pos, len}; r.pos += len; }
    if (seg % 64) return false;                // segments start on word boundaries, so threads never share a word
    #pragma omp parallel for schedule(dynamic, 1)
    for (long long s = 0; s < (long long)nseg; s++) decSeg(S[s].first, S[s].second, W.data(), (u64)s * seg, min(seg, n - (u64)s * seg)); }
  else return false;
  if (r.bad) return false; memcpy(o.data() + at, W.data(), nw * 8); return true; }

static const size_t HDR = 88;
static bool parse(const vector<u8> &f, u64 n[3], size_t off[3]) { size_t pos = HDR; if (f.size() < HDR + 24) return false;
  for (int k = 0; k < 3; k++) { if (pos + 8 > f.size()) return false; memcpy(&n[k], f.data() + pos, 8); pos += 8; if (n[k] > (1ULL << 44)) return false;
    u64 nb = (n[k] + 63) / 64 * 8; if (pos + nb > f.size()) return false; off[k] = pos; pos += nb;
    if (n[k] & 63) { u64 last; memcpy(&last, f.data() + pos - 8, 8); if (last >> (n[k] & 63)) return false; } }  // bits past the end must be 0
  return pos == f.size(); }
static vector<u8> pack(const vector<u8> &f) { vector<u8> o; u64 n[3]; size_t off[3];
  if (!parse(f, n, off)) { put(o, "PBV0", 4); put(o, f.data(), f.size()); putv<u64>(o, fnv(f.data(), f.size())); return o; }
  put(o, "PBV1", 4); put(o, f.data(), HDR);
  static const int order[3] = {2, 1, 0};       // s, O, w
  for (int j = 0; j < 3; j++) { int k = order[j]; u64 nw = (n[k] + 63) / 64; vector<u64> W(nw); memcpy(W.data(), f.data() + off[k], nw * 8); packVec(o, W.data(), n[k], true); }
  putv<u64>(o, fnv(f.data(), f.size())); return o; }
static bool unpack(const vector<u8> &p, vector<u8> &f) { f.clear(); if (p.size() < 12) return false; u64 h; memcpy(&h, p.data() + p.size() - 8, 8);
  if (!memcmp(p.data(), "PBV0", 4)) f.assign(p.begin() + 4, p.end() - 8);
  else if (!memcmp(p.data(), "PBV1", 4)) { Rd r{p.data(), p.size() - 8}; r.pos = 4; f.resize(HDR); r.get(f.data(), HDR); vector<u8> part[3]; static const int order[3] = {2, 1, 0};
    for (int j = 0; j < 3; j++) if (!unpackVec(r, part[order[j]])) return false;
    if (r.bad || r.pos != r.n) return false; for (int k = 0; k < 3; k++) put(f, part[k].data(), part[k].size()); }
  else return false;
  return fnv(f.data(), f.size()) == h; }

static bool readFile(const char *fn, vector<u8> &v) { FILE *f = fopen(fn, "rb"); if (!f) return false; fseek(f, 0, SEEK_END); long long n = ftell(f); fseek(f, 0, SEEK_SET); v.resize(n);
  bool ok = n == 0 || fread(v.data(), 1, n, f) == (size_t)n; fclose(f); return ok; }
static bool writeFile(const char *fn, const vector<u8> &v) { FILE *f = fopen(fn, "wb"); if (!f) return false; bool ok = v.empty() || fwrite(v.data(), 1, v.size(), f) == v.size(); return fclose(f) == 0 && ok; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bvpack pack IN OUT | unpack IN OUT | test IN\n"); return 2; }
  string m = argv[1]; vector<u8> a, b;
  if (!readFile(argv[2], a)) { fprintf(stderr, "bvpack: cannot read %s\n", argv[2]); return 2; }
  if (m == "pack" && argc > 3) { b = pack(a); return writeFile(argv[3], b) ? 0 : 2; }
  if (m == "unpack" && argc > 3) { if (!unpack(a, b)) { fprintf(stderr, "bvpack: %s is damaged or not a bvpack file\n", argv[2]); return 1; } return writeFile(argv[3], b) ? 0 : 2; }
  if (m == "test") { auto t0 = chrono::steady_clock::now(); b = pack(a); auto t1 = chrono::steady_clock::now(); vector<u8> c; bool ok = unpack(b, c) && c == a; auto t2 = chrono::steady_clock::now();
    printf("%s: %zu -> %zu bytes (%.3f), %s, pack %.1f s, unpack %.1f s, %s\n", argv[2], a.size(), b.size(), a.size() ? (double)b.size() / a.size() : 1.0, !memcmp(b.data(), "PBV1", 4) ? "checkpoint layout" : "stored whole",
           chrono::duration<double>(t1 - t0).count(), chrono::duration<double>(t2 - t1).count(), ok ? "round trip exact" : "ROUND TRIP FAILED"); return ok ? 0 : 1; }
  return 2; }
