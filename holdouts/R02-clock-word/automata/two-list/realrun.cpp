// The real runs of the four machines on the two-list machine, with memoised frames.
// A frame z:b is pushed on the stack and later used up; what it does depends only on the runs of the list it reads.
// Results are kept in a trie over those runs (words stored as shared chunks), so 2^k trips cost only their new results.
//   g++ -O3 -march=native -o realrun realrun.cpp
//   ./realrun STATE_FILE [--seconds S] [--log10 L] [--moves N] [--bytes B]
// STATE_FILE is read, and rewritten each minute: line 1 = "running b steps moves maxinner" (bottom frame inf:b, head in D
// on the 0 after it), line 2 = the list of runs. Steps are exact up to 2^64 and rounded after that. Exit 42 on a halt.
// With LR_CKPT set (longrun) the state lives there and starts as a copy of STATE_FILE. Start states: realstart/.
#include <pthread.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
typedef uint32_t u32; typedef uint64_t u64; typedef long double ld; typedef uint16_t tok; typedef uint16_t u16;
static const long INF = 1L << 60;
static std::vector<tok> G; // the list, front at the back, 0 = end marker at index 0
struct Out { int m; long r; ld t; }; // m: 4 merge, 5 zigzag, 6 B; 9 halt; r: run length carried; t: steps
struct Res { uint8_t m; u32 r, off, len; ld t; };
struct Nd { u32 off, len, skip; int term; u32 kid; }; // label = arena[off..off+len), top of the list last
static std::vector<Nd> nd_; static u32 kids = 0; static std::vector<Res> res; static std::vector<u32> arena;
struct Map { std::vector<u64> k; std::vector<u32> v; size_t n = 0, mask;
  Map() { init(1 << 20); } void init(size_t c) { k.assign(c, ~0ULL); v.assign(c, 0); mask = c - 1; n = 0; }
  static u64 h(u64 x) { x ^= x >> 32; x *= 0x9E3779B97F4A7C15ULL; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; return x ^ (x >> 32); }
  long get(u64 x) const { size_t i = h(x) & mask; while (k[i] != ~0ULL) { if (k[i] == x) return v[i]; i = (i + 1) & mask; } return -1; }
  void put(u64 x, u32 y) { if (n * 10 > (mask + 1) * 7) { std::vector<u64> ok; std::vector<u32> ov; ok.swap(k); ov.swap(v); init(ok.size() * 2); for (size_t i = 0; i < ok.size(); i++) if (ok[i] != ~0ULL) put(ok[i], ov[i]); }
    size_t i = h(x) & mask; while (k[i] != ~0ULL) i = (i + 1) & mask; k[i] = x; v[i] = y; n++; } };
static Map edge_, root_;
static size_t maxbytes = 3000000000UL; static u64 hits = 0, miss = 0, danger = 0, near_ = 0, clears = 0; static long depth = 0, maxdepth = 0;
static inline void push(long r) { if (r >> 16) { fprintf(stderr, "run too long\n"); exit(3); } G.push_back(r); }
struct Fr { size_t lw; std::vector<tok> cons; };
static inline u32 pop(Fr &f) { u32 t = G.back(); G.pop_back(); if (G.size() < f.lw) { f.lw = G.size(); f.cons.push_back(t); } if (t == 0) G.push_back(0); return t; }
static Out child(long z, long b, Fr &f);
static Out frame(long z, long b, Fr &f, bool top, bool (*tick)(long, ld)) {
  ld t = 0; long r; int s; Out o; long e, nx;
D:
  if (top && tick(b, t)) return {0, b, t};
  { u32 a = pop(f);
    if (a == 0) { r = 2; s = 1; t += 3; goto ZZ; }
    u32 n = pop(f); t += a == 1 ? 7 : a + 10 + n;
    if (a == 1) { r = 3 + n; s = 0; goto ZZ; }
    if (a == 2) { b += 4 + n; goto D; }
    if (z == 1 && b == 1 && a >= 9) danger++;
    o = child(a - 2, 4 + n, f); goto AP; }
AP:
  t += o.t;
  if (o.m == 9) return {9, 0, t};
  if (o.m == 4) { b += o.r; goto D; }
  if (o.m == 5) { r = o.r; s = 0; goto ZZ; }
  if (b >= 2) { b -= 2; nx = pop(f); r = 3 + nx; t += o.r + 6;
    if (o.r == 0) { if (b) { s = 0; goto ZZ; } z -= 1; b = 1 + r; t += b; if (z == 0) return {4, b, t}; goto D; }
    e = o.r - 1; t += 1 + r; if (b == 0) { z += e; b = 1 + r; goto D; } if (e == 0) { b += 1 + r; goto D; }
    o = child(e, 1 + r, f); goto AP; }
  t += 3; if (z == 1) return {9, 0, t};
  if (z <= 5) near_++;
  r = o.r + 3; z -= 2; goto BZ;
ZZ: // s = 0: C, 1: E, moving left over b ones
  t += b;
  if (b > 0) { if (s == 1) { push(r); r = 0; b--; s = 0; if (b == 0) goto ZE; }
    r++; b--; s = 1; // C over a one
    if (b > 0) { push(r); b--; for (long i = 0; i < b / 2; i++) G.push_back(1); if (b & 1) { r = 1; s = 1; } else { r = 0; s = 0; } } }
ZE:
  if (s == 0) { z -= 1; b = 1 + r; t += b; if (z == 0) return {4, b, t}; goto D; }
  push(r); z -= 1; r = 0; t += 1;
BZ:
  if (z == 0) return {6, r, t};
  r++; z--; t += 1; if (z == 0) return {5, r, t};
  z--; b = 1 + r; t += b; if (z == 0) return {4, b, t};
  goto D;
}
static void took(Fr &f, size_t newlw) { // the runs from the current top down to newlw are read by f too
  if (newlw < f.lw) { for (size_t i = f.lw; i-- > newlw;) f.cons.push_back(G[i]); f.lw = newlw; } }
// ---- words are kept as lists of shared chunks. A cut falls where the last 4 runs hash to 0 mod 16, or after 48 runs.
struct Ck { u32 off; u16 len; }; static std::vector<Ck> ck; static std::vector<tok> pool; static Map ckmap;
static u32 chunk(const tok *p, u32 n) { u64 h = n; for (u32 i = 0; i < n; i++) { h = (h ^ p[i]) * 0xBF58476D1CE4E5B9ULL; h ^= h >> 31; } if (h > ~0ULL - 1000) h = 7;
  for (;; h++) { long c = ckmap.get(h); if (c < 0) break; if (ck[c].len == n && !memcmp(&pool[ck[c].off], p, 2UL * n)) return c; }
  u32 id = ck.size(); ck.push_back({(u32)pool.size(), (u16)n}); pool.insert(pool.end(), p, p + n); ckmap.put(h, id); return id; }
static inline bool cut(u32 a, u32 b, u32 c, u32 d) { u64 w = ((u64)a << 48 | (u64)b << 32 | (u64)c << 16 | d) * 0x9E3779B97F4A7C15ULL; w ^= w >> 32; w *= 0xBF58476D1CE4E5B9ULL; return (w >> 60) == 0; }
static void put_label(const tok *top, size_t n) { size_t st = 0; // runs top[-1], top[-2], ... in reading order
  for (size_t i = 0; i < n; i++) { size_t l = i + 1 - st; if (i + 1 == n || l == 48 || (l >= 4 && cut(top[-(long)i - 1], top[-(long)i], top[-(long)i + 1], top[-(long)i + 2]))) { arena.push_back(chunk(top - i - 1, l)); st = i + 1; } } }
static void put_word(const tok *p, size_t n) { size_t st = 0;
  for (size_t i = 0; i < n; i++) { size_t l = i + 1 - st; if (i + 1 == n || l == 48 || (l >= 4 && cut(p[i], p[i - 1], p[i - 2], p[i - 3]))) { arena.push_back(chunk(p + st, l)); st = i + 1; } } }
static inline bool match(const Nd &N, size_t i) { size_t left = N.len, sk = N.skip; const tok *g = G.data() + i; const u32 *id = &arena[N.off];
  while (left) { const Ck &C = ck[*id++]; size_t n = C.len - sk, m = n < left ? n : left; if (memcmp(g - m, &pool[C.off] + n - m, 2 * m)) return false; g -= m; left -= m; sk = 0; } return true; }
static size_t common(const Nd &N, const tok *g, size_t max) { size_t k = 0, sk = N.skip; const u32 *id = &arena[N.off];
  for (;;) { const Ck &C = ck[*id++]; for (size_t j = C.len - sk; j-- > 0;) { if (k == N.len || k == max || pool[C.off + j] != g[-(long)k - 1]) return k; k++; } sk = 0; if (k == N.len) return k; } }
static size_t bytes() { return 4 * arena.size() + sizeof(Nd) * nd_.size() + sizeof(Res) * res.size() + 8 * ck.size() + 2 * pool.size() + 12 * (edge_.k.size() + root_.k.size() + ckmap.k.size()); }
static void clearall() { edge_.init(1 << 20); root_.init(1 << 20); ckmap.init(1 << 20); nd_.clear(); res.clear(); arena.clear(); ck.clear(); pool.clear(); kids = 0; clears++; }
static Out child(long z, long b, Fr &f) {
  if (z >> 32 || b >> 32 || pool.size() >> 32 || arena.size() >> 32) { fprintf(stderr, "overflow\n"); exit(3); }
  u64 rk = (u64)z << 32 | (u64)b; long nd = root_.get(rk); size_t i = G.size();
  while (nd >= 0) { const Nd &N = nd_[nd]; if (i < N.len || !match(N, i)) { nd = -1; break; } i -= N.len; if (N.term >= 0) break; nd = i ? edge_.get((u64)N.kid << 32 | G[i - 1]) : -1; }
  if (nd >= 0) { hits++; const Res &R = res[nd_[nd].term]; took(f, i); G.resize(i + R.len); tok *g = G.data() + i; const u32 *id = &arena[R.off]; for (size_t left = R.len; left;) { const Ck &C = ck[*id++]; memcpy(g, &pool[C.off], 2UL * C.len); g += C.len; left -= C.len; } return {R.m, (long)R.r, R.t}; }
  miss++; Fr g; g.lw = G.size(); if (++depth > maxdepth) maxdepth = depth;
  Out o = frame(z, b, g, false, 0); depth--;
  if (o.m == 9) return o;
  if ((miss & 1023) == 0 && bytes() > maxbytes) clearall();
  Res R; R.m = o.m; R.r = o.r; R.off = arena.size(); R.len = G.size() - g.lw; R.t = o.t; put_word(G.data() + g.lw, R.len); int ri = res.size(); res.push_back(R);
  size_t left = g.cons.size(); std::vector<tok> rd(g.cons.rbegin(), g.cons.rend()); // rd[left-1] is the next run read
  auto leaf = [&]() { u32 o1 = arena.size(); put_label(rd.data() + left, left); nd_.push_back({o1, (u32)left, 0, ri, ++kids}); };
  long n = root_.get(rk);
  if (n < 0) { root_.put(rk, nd_.size()); leaf(); }
  else for (;;) { Nd N = nd_[n]; size_t k = common(N, rd.data() + left, left);
    if (k < N.len) { // split: the upper part keeps the id
      u32 m = nd_.size(), off = N.off; size_t sk = N.skip + k; while (sk >= ck[arena[off]].len) sk -= ck[arena[off++]].len;
      tok first = pool[ck[arena[off]].off + ck[arena[off]].len - sk - 1];
      nd_.push_back({off, (u32)(N.len - k), (u32)sk, N.term, N.kid}); u32 nk = ++kids; nd_[n] = {N.off, (u32)k, N.skip, -1, nk}; edge_.put((u64)nk << 32 | first, m);
      left -= k; edge_.put((u64)nk << 32 | rd[left - 1], nd_.size()); leaf(); break; }
    left -= k; if (left == 0) break; u64 ek = (u64)N.kid << 32 | rd[left - 1]; long c = edge_.get(ek); if (c < 0) { edge_.put(ek, nd_.size()); leaf(); break; } n = c; }
  if (g.lw < f.lw) { size_t base = g.lw + g.cons.size(); for (size_t p = f.lw; p-- > g.lw;) f.cons.push_back(g.cons[base - 1 - p]); f.lw = g.lw; }
  return o;
}
// ---- driver
static std::string path, lrdir; static double seconds = 1e18, tolog = 1e18; static ld T0 = 0; static u64 moves = 0; static time_t t0, last; static u64 maxmoves = ~0ULL; static int maxeven = 0; static double nextprint = 0; static u64 evs[8]; static FILE *lg;
static void write_state(long b, ld t, const char *st) { std::string p = path + ".tmp"; FILE *f = fopen(p.c_str(), "w"); fprintf(f, "%s %ld %.18Lg %llu %d\n", st, b, t, (unsigned long long)moves, maxeven); for (size_t i = G.size(); i-- > 1;) fprintf(f, "%u ", G[i]); fprintf(f, "\n"); fclose(f); rename(p.c_str(), path.c_str()); }
static bool tick(long b, ld t) { moves++; ld tt = T0 + t; int ev = 0; for (size_t i = 2; i < G.size(); i++) ev += G[i] % 4 == 2; if (ev > maxeven) { maxeven = ev; fprintf(lg, "  first list with %d inner runs 2 mod 4: move %llu log10 steps %.2Lf\n", ev, (unsigned long long)moves, log10l(tt + 1)); }
  evs[ev > 7 ? 7 : ev]++;
  double l = log10l(tt + 1); time_t now = time(0);
  if (l >= nextprint || now - last >= 60) { fprintf(lg, "%lds moves %llu log10 steps %.2f base %ld runs %zu nodes %zu arena %zu depth %ld danger %llu\n", (long)(now - t0), (unsigned long long)moves, l, b, G.size() - 1, nd_.size(), arena.size(), maxdepth, (unsigned long long)danger); fflush(lg); if (!lrdir.empty()) { FILE *p = fopen((lrdir + "/PROGRESS.tmp").c_str(), "w"); fprintf(p, "10^%.1f steps, %llu moves, %zu runs, no halt\n", l, (unsigned long long)moves, G.size() - 1); fclose(p); rename((lrdir + "/PROGRESS.tmp").c_str(), (lrdir + "/PROGRESS").c_str()); } nextprint = std::fmax(l * 1.25, l + 5); last = now; write_state(b, tt, "running"); }
  return moves >= maxmoves || l >= tolog || now - t0 >= seconds; }
static void *work(void *) { FILE *f = fopen(path.c_str(), "r"); char st[32]; long b; unsigned long long mv; if (!f || fscanf(f, "%31s %ld %Lf %llu %d", st, &b, &T0, &mv, &maxeven) != 5) { puts("bad state"); exit(2); } moves = mv; std::vector<u32> l; u32 x; while (fscanf(f, "%u", &x) == 1) l.push_back(x); fclose(f); G.assign(1, 0); for (size_t i = l.size(); i-- > 0;) G.push_back(l[i]);
  Fr top; top.lw = 0; Out o = frame(INF, b, top, true, tick);
  if (o.m == 9) { fprintf(lg, "HALT log10 steps %.4Lf  steps %.18Lg\n", log10l(T0 + o.t), T0 + o.t); FILE *h = fopen((path + ".halt").c_str(), "w"); fprintf(h, "HALT %.18Lg moves %llu\n", T0 + o.t, (unsigned long long)moves); fclose(h); }
  else { write_state(o.r, T0 + o.t, "running"); fprintf(lg, "stopped moves %llu log10 steps %.2Lf lists by inner runs 2 mod 4: %llu %llu %llu %llu %llu; danger %llu near %llu nodes %zu clears %llu hits %llu miss %llu bytes each %.0f\n", (unsigned long long)moves, log10l(T0 + o.t), (unsigned long long)evs[0], (unsigned long long)evs[1], (unsigned long long)evs[2], (unsigned long long)evs[3], (unsigned long long)evs[4], (unsigned long long)danger, (unsigned long long)near_, nd_.size(), (unsigned long long)clears, (unsigned long long)hits, (unsigned long long)miss, (double)bytes() / res.size()); }
  fflush(lg); exit(o.m == 9 ? 42 : 0); }
int main(int c, char **v) { lg = stdout; path = v[1]; if (getenv("LR_CKPT")) { std::string p = std::string(getenv("LR_CKPT")) + "/state.txt"; FILE *f = fopen(p.c_str(), "r"); if (f) fclose(f); else { std::string c = "cp " + path + " " + p + ".tmp && mv " + p + ".tmp " + p; if (system(c.c_str())) return 2; } path = p; lrdir = getenv("LR_CKPT"); } for (int i = 2; i + 1 < c; i += 2) { if (!strcmp(v[i], "--seconds")) seconds = atof(v[i + 1]); if (!strcmp(v[i], "--log10")) tolog = atof(v[i + 1]); if (!strcmp(v[i], "--moves")) maxmoves = atol(v[i + 1]); if (!strcmp(v[i], "--bytes")) maxbytes = atof(v[i + 1]); }
  t0 = last = time(0); pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, 2UL << 30); pthread_t th; pthread_create(&th, &a, work, 0); pthread_join(th, 0); }
