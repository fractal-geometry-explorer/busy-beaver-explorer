// Follows the levels of the table 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB exactly, until a level halts.
//
// A level is (b, tail) (LEVELS.md). The next b and tail follow from b mod 48, except at counter levels. There the binary digits of
// V, about b/4, are read once from the lowest one: a machine with a word W as its state gives the visits, and the word left at the
// end gives the next tail. The words are numbered as they come up; steps over one digit are kept in a graph and steps over
// 8 digits in a table. Between counters b is kept as (M U + A) / (2^s 3^e), with U the digits read last.
//
//   g++ -O3 -std=c++20 -march=native -pthread -o hunt hunt.cpp -lgmpxx -lgmp
//   ./hunt check                             against plain simulation (1 minute)
//   ./hunt B LEVELS SECONDS CKPT [PRINT]     from (B, tail R), or from the file CKPT if there is one
#define main levels_main  // plain simulation, visits and tails from levels.cpp
#include "levels.cpp"
#undef main
#include <algorithm>
#include <atomic>
#include <functional>
#include <mutex>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <gmpxx.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <unistd.h>

// ---- visits next to the end of the tape ----
// local visits: only the word W right of the untouched digits is simulated
enum { V_OK, V_NEED, V_HALT, V_SLOW };
// runs one visit on W; on V_OK gives R, the cells from the old start of W on
static int local_visit(const string& W, string& R, long* steps = 0) {
  static thread_local vector<unsigned char> t;
  int n = W.size(); if ((int)t.size() < n + 64) t.resize(2 * n + 256);
  for (int i = 0; i < n; i++) t[i] = W[i] - '0';
  memset(&t[n], 0, 48);
  int p = 0, s = 0, high = n, exits = 0;
  for (long k = 0; k < 100000 + 100L * n; k++) {
    const int c = t[p]; if (WRITE[s][c] < 0) return V_HALT;
    t[p] = WRITE[s][c]; const int q = NEXT[s][c]; p += MOVE[s][c]; s = q; if (steps) ++*steps;
    if (p >= high) { high = p + 1; if (high + 2 >= (int)t.size()) t.resize(2 * t.size(), 0); t[high] = 0; if (high > n + 40) t[high + 1] = 0; }
    if (p < 0) {
      if (exits == 0 && s == 3) { exits = 1; s = 1; p = 0; continue; }
      if (exits == 1 && s == 2) { while (high > 0 && !t[high - 1]) high--; R.resize(high); for (int i = 0; i < high; i++) R[i] = '0' + t[i]; return V_OK; }
      return V_NEED;
    }
  }
  return V_SLOW;
}
struct St { string W, P; bool need = false, wait = false; long v = 0; int bad = 0; };
// wait: a visit is done and the digit to the left decides the new word (W holds R)
static void settle(St& a) {
  string R; a.need = false;
  while (!a.wait) {
    int r = local_visit(a.W, R);
    if (r == V_NEED) return; // needs the digit in front of W
    if (r != V_OK) { a.bad = r; return; }
    a.v++;
    if (R.size() < 2 || R[0] != '0' || R[1] != '0') { a.P = a.W; a.W = R; a.wait = true; } else a.W = R.substr(2);
  }
}
static void feed(St& a, int d) {
  if (a.wait) a.W = (d ? "111" : "1") + a.W; else a.W = (d ? "11100" : "100") + a.W;
  a.wait = false; settle(a);
}
// the word before the last visit, if the state waits for a digit
static St whole(const St& a) { St b = a; if (a.wait) { b.W = a.P; b.wait = false; b.v--; } return b; }
// ---- level types and learned rules b -> b', for tails with at most one run that grows with b
struct Type { string pre, w, suf; long num = 0, add = 0, den = 1; // tail = pre w^((num*b+add)/den) suf
  bool operator<(const Type& o) const { return std::tie(pre, w, suf, num, add, den) < std::tie(o.pre, o.w, o.suf, o.num, o.add, o.den); }
  string at(long b) const { return w.empty() ? pre : pre + rep(w, (num * b + add) / den) + suf; }
  bool exact(long b) const { return w.empty() || (num * b + add) % den == 0; }
  string show() const { return w.empty() ? pre : pre + " (" + w + ")^((" + std::to_string(num) + "b+" + std::to_string(add) + ")/" + std::to_string(den) + ") " + suf; } };
enum { R_LIN, R_HALT, R_CNT, R_NCNT, R_BAD };
struct Rule { int kind = R_BAD; long slope4 = 0, k4 = 0; int next = -1; string note; }; // b' = (slope4*b + k4)/4
static const string SEP = "1001111100011", SEP2 = "11110011", S_TAIL = "100111101111001";
static bool grow(const string& a, const string& b, Type& t, long& n1, long& d) { // b = a with d more copies of a word
  if (b.size() <= a.size()) return false; size_t x = b.size() - a.size();
  for (int L : {3, 6, 5}) { if (x % L) continue; 
    for (size_t i = 0; i + L <= b.size() && i + x <= b.size(); i++) { if (i && (i > a.size() || a[i - 1] != b[i - 1])) break;
      if (a.compare(i, string::npos, b, i + x, string::npos) != 0) continue;
      string w = b.substr(i, L); bool ok = true; for (size_t j = 0; j < x; j += L) ok &= b.compare(i + j, L, w) == 0; if (!ok) continue;
      n1 = 0; size_t e = i; while (a.compare(e, L, w) == 0 && e + L <= a.size()) e += L, n1++;
      if (n1 < 3) continue; t.pre = a.substr(0, i); t.w = w; t.suf = a.substr(e); d = x / L; return true; } }
  return false; }
struct Rules { map<Type, int> id; vector<Type> ty; map<std::pair<int, int>, Rule> r;
  int get(const Type& t) { auto it = id.find(t); if (it != id.end()) return it->second; int i = ty.size(); id[t] = i; ty.push_back(t); return i; }
  int S = get({S_TAIL, "", ""});
  bool res(int t, long b, long& v, string& tail, bool& halt) { Visits V(rep("100", b + 1) + ty[t].at(b)); v = 0; int q; while ((q = V.visit()) == OK) if (++v > 100000) return false; halt = q == HALT; tail = V.tail; return q == LEVEL || halt; }
  const Rule& rule(int t, int m) { // b = m mod 48
    auto key = std::make_pair(t, m); auto it = r.find(key); if (it != r.end()) return it->second; Rule R;
    if (t == S) { R.kind = m & 1 ? R_CNT : R_NCNT; return r[key] = R; }
    long b[4], v[4]; string T[4]; bool h[4], ok = true; int extra = ty[t].pre.size() / 3; b[0] = 96 + 48 * (extra / 24) + m;
    for (int i = 0; i < 4; i++) { b[i] = b[0] + 48 * i; if (!ty[t].exact(b[i])) { R.note = "inexact"; return r[key] = R; } ok &= res(t, b[i], v[i], T[i], h[i]); }
    if (!ok) { R.note = "no end"; return r[key] = R; }
    if (h[0] && h[1] && h[2] && h[3]) { R.kind = R_HALT; return r[key] = R; }
    if (h[0] || h[1] || h[2] || h[3]) { R.note = "mixed halt"; return r[key] = R; }
    long B[4]; for (int i = 0; i < 4; i++) B[i] = b[i] + v[i]; long s = B[1] - B[0];
    if (B[2] - B[1] != s || B[3] - B[2] != s || s % 12) { R.note = "not linear"; return r[key] = R; }
    R.slope4 = s / 12; R.k4 = 4 * B[0] - R.slope4 * b[0]; Type N;
    if (T[0] == T[1] && T[1] == T[2] && T[2] == T[3]) N.pre = T[0];
    else { long n, d, n2, d2; Type N2; if (!grow(T[0], T[1], N, n, d) || !grow(T[2], T[3], N2, n2, d2) || d != d2 || n2 != n + 2 * d || N.pre != N2.pre || N.suf != N2.suf || N.w != N2.w) { R.note = "tail " + T[0] + " / " + T[1]; return r[key] = R; }
      long g = std::__gcd(d, s); N.num = d / g; N.den = s / g; N.add = n * N.den - N.num * B[0]; 
      for (int i = 0; i < 4; i++) if (N.at(B[i]) != T[i]) { R.note = "tail fit"; return r[key] = R; } }
    R.kind = R_LIN; R.next = get(N); return r[key] = R; } };
// After a counter level: the next tail and the visits, from the word W left when all digits are read.
// X = (100)^z W, or (100)^c SEP2 (100)^z W; a stretch of 0 digits repeats with period 2, 3 or 4.
static const int PER = 12, BASE = 72;
struct End { int kind = R_BAD; long v = 0, sz = 0, sc = 0; int next = -1; string note; }; // visits = v + sz (z - z0)/12 + sc (c - c0)/12
static End finish(Rules& Q, const St& a, int zr, int cr, bool nested) {
  End e; long v[6]; string T[6]; int halts = 0, z0 = BASE + zr, c0 = BASE + cr, n = nested ? 6 : 3;
  static const int dz[6] = {0, 1, 2, 0, 0, 1}, dc[6] = {0, 0, 0, 1, 2, 1};
  for (int i = 0; i < n; i++) {
    Visits V((nested ? rep("100", c0 + PER * dc[i]) + SEP2 : "") + rep("100", z0 + PER * dz[i]) + a.W); int q; v[i] = 0;
    while ((q = V.visit()) == OK) if (++v[i] > 100000) { e.note = "no end"; return e; }
    halts += q == HALT; T[i] = V.tail; if (q != LEVEL && q != HALT) { e.note = "odd"; return e; } }
  if (halts == n) { e.kind = R_HALT; e.v = v[0]; return e; }
  if (halts) { e.note = "mixed halt"; return e; }
  e.v = v[0]; e.sz = v[1] - v[0]; e.sc = nested ? v[3] - v[0] : 0; bool lin = true;
  for (int i = 0; i < n; i++) lin &= T[i] == T[0] && v[i] == v[0] + dz[i] * e.sz + dc[i] * e.sc;
  if (!lin) { e.note = "finish: " + T[0] + " / " + T[1] + " / " + T[2]; return e; }
  e.kind = R_LIN; e.next = Q.get({T[0], "", ""}); return e; }
typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128; typedef __int128 i128;
[[noreturn]] static void die(const string& s) { printf("STOPPED: %s\n", s.c_str()); fflush(stdout); exit(9); }

// ---- the graph of states ----
#ifndef MINI
#define MINI 4000
#endif
#ifndef MAXNODE
#define MAXNODE 70000000u
#endif
static const u32 NONE = ~0u, MAXROW = 4000000u, TEMP = 1u << 14, SLOTS = 1u << 27;
static const int NT = 4;
struct Slot { u64 h, g; u32 node; int off; };
template <class T> static T* huge(size_t n, bool thp = true) { void* p = mmap(0, n * sizeof(T), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) die("no memory"); if (thp) madvise(p, n * sizeof(T), MADV_HUGEPAGE); return (T*)p; }
static Slot* slots; static u32 *edge, *row_of, *table; static int16_t* cost; static u64* place; static unsigned char* arena; static u64 used = 0;
static u32 nnodes = 0, nrows = 0; static u32 node_of_row[MAXROW]; static std::mutex mu;
static std::unordered_map<string, vector<u32>> alike;
static std::atomic<long> simulated{0}, walks{0}, temps_used{0};
// a state is stored as the word before its last visit, which is W itself if it does not wait
static void store(u32 n, const St& a) { const string& w = a.wait ? a.P : a.W; if (w.size() > 60000) die("long word"); place[n] = used; arena[used++] = w.size() & 255; arena[used++] = w.size() >> 8; arena[used++] = a.wait;
  for (size_t i = 0; i < w.size(); i += 8) { int x = 0; for (size_t j = 0; j < 8 && i + j < w.size(); j++) x |= (w[i + j] - '0') << j; arena[used++] = x; } }
static St load(u32 n) { const unsigned char* p = arena + place[n]; int len = p[0] | p[1] << 8; bool wait = p[2]; St a; a.W.resize(len); for (int i = 0; i < len; i++) a.W[i] = '0' + (p[3 + i / 8] >> (i & 7) & 1);
  if (wait) { settle(a); a.v = 0; if (!a.wait) die("stored word"); } else a.need = true; return a; }
static string keyof(const St& a) { return a.W + (a.wait ? "w" : "n"); }
static void hashes(const string& k, u64& h, u64& g) { h = 0x9E3779B97F4A7C15ull; g = 0xC2B2AE3D27D4EB4Full; for (unsigned char c : k) { h = (h ^ c) * 0x100000001B3ull; h ^= h >> 29; g = (g + c) * 0xD6E8FEB86659FD93ull; g ^= g >> 32; } h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 32; if (!h) h = 1; }
static bool same(const St& a, const St& b, int& off, int depth) { // the same future up to a constant number of visits
  if (a.W == b.W && a.wait == b.wait) { off = b.v - a.v; return true; } if (!depth) return false; int o[2];
  for (int d = 0; d < 2; d++) { St x = a, y = b; x.v = y.v = 0; feed(x, d); feed(y, d); if (x.bad || y.bad || !same(x, y, o[d], depth - 1)) return false; o[d] += b.v - a.v; }
  off = o[0]; return o[0] == o[1]; }
// number of a state; v is corrected by the offset of its representative. NONE if there is no room.
static u32 number(const St& a, long& v) {
  string k = keyof(a); u64 h, g; hashes(k, h, g); std::lock_guard<std::mutex> lock(mu); size_t i = h & (SLOTS - 1);
  for (; slots[i].h; i = (i + 1) & (SLOTS - 1)) if (slots[i].h == h && slots[i].g == g) { v += slots[i].off; return slots[i].node; }
  if (nnodes >= MAXNODE) return NONE;
  St base = a; base.v = 0; u32 n = NONE; int off = 0;
  if (nnodes < MINI) { St x = base, y = base; for (int d : {1, 0, 1, 1, 0, 0, 1}) feed(x, d); for (int d : {0, 1, 1, 0, 1, 0, 0}) feed(y, d); auto& c = alike[keyof(x) + keyof(y) + std::to_string(x.v - y.v)];
    for (size_t j = 0; j < c.size() && j < 3 && n == NONE; j++) if (same(load(c[j]), base, off, 5)) n = c[j]; if (n == NONE) c.push_back(nnodes), off = 0; }
  if (n == NONE) { n = nnodes; store(n, a); __atomic_store_n(&nnodes, n + 1, __ATOMIC_RELEASE); }
  slots[i] = {h, g, n, off}; v += off; return n; }
struct Tmp { u32 node; St a; }; static vector<Tmp> temps(NT * TEMP); static u32 tnext[NT];
static u32 row(u32 n, const St& a, int th) {
  if (n != NONE) { u32 r = __atomic_load_n(&row_of[n], __ATOMIC_ACQUIRE); if (r) return r - 1;
    if (__atomic_load_n(&nrows, __ATOMIC_RELAXED) < MAXROW) { std::lock_guard<std::mutex> lock(mu); if (row_of[n]) return row_of[n] - 1; if (nrows < MAXROW) { node_of_row[nrows] = n; __atomic_store_n(&row_of[n], nrows + 1, __ATOMIC_RELEASE); return __atomic_fetch_add(&nrows, 1, __ATOMIC_RELAXED); } } }
  temps_used++; u32 i = th * TEMP + tnext[th]++ % TEMP; temps[i].node = n; if (n == NONE) temps[i].a = a; memset(table + ((size_t)MAXROW + i) * 256, 255, 1024); return MAXROW + i; }
static u32 miss(u32 r, int byte, int th, long& v) { // the step over 8 digits that the table does not have
  St a; u32 n; if (r < MAXROW) n = node_of_row[r]; else { n = temps[r - MAXROW].node; if (n == NONE) a = temps[r - MAXROW].a; } v = 0; walks.fetch_add(1, std::memory_order_relaxed);
  for (int i = 0; i < 8; i++) { size_t d = byte >> i & 1; if (n != NONE) { u32 e = __atomic_load_n(&edge[2 * (size_t)n + d], __ATOMIC_ACQUIRE); if (e) { v += cost[2 * (size_t)n + d]; n = e - 1; continue; } a = load(n); }
    a.v = 0; feed(a, d); simulated.fetch_add(1, std::memory_order_relaxed); if (a.bad) die("bad word " + a.W); long w = a.v; u32 m = number(a, w); v += w;
    if (n != NONE && m != NONE && w > -30000 && w < 30000) { cost[2 * (size_t)n + d] = w; __atomic_store_n(&edge[2 * (size_t)n + d], m + 1, __ATOMIC_RELEASE); } n = m; }
  u32 q = row(n, a, th); if (q < MAXROW && r < MAXROW && v + 256 >= 0 && v + 256 < 1023) __atomic_store_n(&table[(size_t)r * 256 + byte], q | (u32)(v + 256) << 22, __ATOMIC_RELEASE); return q; }

// ---- reading digits ----
static inline u32 one(u32 r, int byte, int th, long& sum) { u32 e = __atomic_load_n(&table[(size_t)r * 256 + byte], __ATOMIC_ACQUIRE); if (e != NONE) { sum += (long)(e >> 22) - 256; return e & 0x3fffff; } long v; r = miss(r, byte, th, v); sum += v; return r; }
static u32 scalar(const unsigned char* p, size_t n, u32 r, int th, long& sum) { for (size_t i = 0; i < n; i++) r = one(r, p[i], th, sum); return r; }
static const int LANES = 32;
static void lanes(const unsigned char* const* p, size_t n, u32* r, long* sums, int th) { // n is a multiple of 4
  __m512i st[2] = {_mm512_loadu_si512(r), _mm512_loadu_si512(r + 16)}, acc[2] = {_mm512_setzero_si512(), _mm512_setzero_si512()};
  const __m512i ff = _mm512_set1_epi32(255), lo = _mm512_set1_epi32(0x3fffff), esc = _mm512_set1_epi32(-1); alignas(64) u32 w[LANES]; long extra[LANES] = {0}; size_t since = 0;
  auto flush = [&] { alignas(64) u32 a[LANES]; _mm512_store_si512(a, acc[0]); _mm512_store_si512(a + 16, acc[1]); for (int i = 0; i < LANES; i++) sums[i] += a[i]; acc[0] = acc[1] = _mm512_setzero_si512(); };
  for (size_t i = 0; i < n; i += 4) { for (int l = 0; l < LANES; l++) memcpy(&w[l], p[l] + i, 4);
    __m512i d[2] = {_mm512_load_si512(w), _mm512_load_si512(w + 16)};
    for (int k = 0; k < 4; k++) for (int h = 0; h < 2; h++) { __m512i ix = _mm512_or_si512(_mm512_slli_epi32(st[h], 8), _mm512_and_si512(d[h], ff)); d[h] = _mm512_srli_epi32(d[h], 8);
      __m512i e = _mm512_i32gather_epi32(ix, table, 4); __mmask16 bad = _mm512_cmpeq_epi32_mask(e, esc);
      if (__builtin_expect(bad, 0)) { alignas(64) u32 E[16], X[16]; _mm512_store_si512(E, e); _mm512_store_si512(X, ix);
        for (int l = 0; l < 16; l++) if (bad >> l & 1) { long v = 0; u32 q = one(X[l] >> 8, X[l] & 255, th, v); extra[h * 16 + l] += v; E[l] = q | 256u << 22; } e = _mm512_load_si512(E); }
      acc[h] = _mm512_add_epi32(acc[h], _mm512_srli_epi32(e, 22)); st[h] = _mm512_and_si512(e, lo); }
    if ((since += 4) > 1500000) { flush(); since = 0; } }
  flush(); for (int l = 0; l < LANES; l++) sums[l] += extra[l] - 256 * (long)n; _mm512_storeu_si512(r, st[0]); _mm512_storeu_si512(r + 16, st[1]); }

struct Pool { std::atomic<long> go{0}; std::atomic<int> left{0}; std::function<void(int)> f; vector<std::thread> t; std::atomic<bool> stop{false};
  Pool() { for (int i = 1; i < NT; i++) t.emplace_back([this, i] { long seen = 0; for (;;) { int k = 0; while (go.load(std::memory_order_acquire) == seen) { if (stop) return; if (++k > 20000) std::this_thread::yield(); else _mm_pause(); } seen++; f(i); left--; } }); }
  void run(std::function<void(int)> g) { f = g; left = NT - 1; go++; g(0); while (left.load(std::memory_order_acquire)) _mm_pause(); }
  ~Pool() { stop = true; for (auto& x : t) x.join(); } };
static Pool* pool; static long redo = 0; static u32 rsync;
static const size_t SMALL = 40000;
static u32 read_digits(const unsigned char* p, size_t n, u32 r, long& sum) {
  const size_t WARM = 128; if (n < SMALL) return scalar(p, n, r, 0, sum);
  int C = NT * LANES; size_t len = (n / C) & ~(size_t)3; static vector<u32> s(C), e(C); static vector<long> v(C); static vector<const unsigned char*> q(C);
  for (int c = 0; c < C; c++) q[c] = p + c * len, v[c] = 0;
  pool->run([&](int th) { for (int c = th * LANES; c < (th + 1) * LANES; c++) { long dummy = 0; s[c] = c ? scalar(q[c] - WARM, WARM, rsync, th, dummy) : r; if (s[c] >= MAXROW) { s[c] = rsync; } e[c] = s[c]; }
    lanes(&q[th * LANES], len, &e[th * LANES], &v[th * LANES], th); });
  // temporary rows are not compared: they count as different
  for (int c = 0; c < C; c++) { if (c && (s[c] != e[c - 1] || s[c] >= MAXROW)) { redo++; v[c] = 0; e[c] = scalar(q[c], len, e[c - 1], 0, v[c]); } sum += v[c]; }
  return scalar(p + C * len, n - C * len, e[C - 1], 0, sum); }

// ---- the number: value = (M U + A) / (2^s 3^e), U = limbs ----
struct Num { vector<u64> U; size_t n = 0; int m9 = 0; long pop = 0; }; // U mod 9, ones of U
struct Aff { u64 M = 1; i128 A = 0; int s = 0, e = 0; };
static void reduce(Aff& f) { while (f.s && !(f.M & 1) && !(f.A & 1)) f.M >>= 1, f.A /= 2, f.s--; if (f.e && f.M % 3 == 0 && f.A % 3 == 0) f.M /= 3, f.A /= 3, f.e = 0; }
static int mod9(i128 x) { int r = (int)(x % 9); return r < 0 ? r + 9 : r; }
static u64 low_bits(const Num& N, const Aff& f) { u128 u = N.U[0]; if (N.n > 1) u |= (u128)N.U[1] << 64; u128 t = u * f.M + (u128)f.A; if (f.e) { u128 inv = ((u128)0xAAAAAAAAAAAAAAAAull << 64) | 0xAAAAAAAAAAAAAAABull; t *= inv; } if (f.s > 100) die("shift"); return (u64)(t >> f.s); } // right modulo 2^28 at least
static int mod3(const Num& N, const Aff& f) { int t = mod9((i128)(f.M % 9) * N.m9 + mod9(f.A)); if (f.e) { if (t % 3) die("not a multiple of 3"); t /= 3; } t %= 3; return f.s & 1 ? t * 2 % 3 : t; }
static void check_exact(const Num& N, const Aff& f) { u128 u = N.U[0]; if (N.n > 1) u |= (u128)N.U[1] << 64; u128 t = u * f.M + (u128)f.A; if (f.s && (t & (((u128)1 << f.s) - 1))) die("not a multiple of a power of 2"); }
// N <- value of f; U mod 9 and the ones on the way
static void apply(Num& N, const Aff& f) {
  check_exact(N, f); if (f.s > 63) die("shift over 63"); if (f.M >> 58) die("factor too big"); static vector<u64> out; size_t n = N.n, m = n + 2; if (out.size() < m + 4) out.resize(m + m / 4 + 64); if (N.U.size() < m + 1) N.U.resize(m + m / 4 + 64);
  N.U[n] = N.U[n + 1] = N.U[n + 2 < N.U.size() ? n + 2 : n + 1] = 0; const u64* u = N.U.data(); u64* o = out.data(); const u64 INV = 0xAAAAAAAAAAAAAAABull, T1 = 0x5555555555555555ull, T2 = 0xAAAAAAAAAAAAAAAAull;
  const int T = m * 8 >= SMALL ? NT : 1; size_t cut[NT + 1]; for (int i = 0; i <= T; i++) cut[i] = m * i / T; int pre[NT + 1] = {0}; long pops[NT] = {0}; u64 first[NT], last[NT]; int nine[NT]; std::atomic<bool> ripple{false};
  auto sum3 = [&](int th) { u128 s = 0; for (size_t i = cut[th]; i < cut[th + 1]; i++) s += u[i]; pre[th + 1] = (int)(s % 3); };
  auto work = [&](int th) {
    i128 c = f.A; u64 h = 0; size_t a = cut[th], z = cut[th + 1];
    if (th) { u128 lo = 0, hi = f.M; for (size_t i = a - 6; i < a; i++) { lo = ((u128)f.M * u[i] + lo) >> 64; hi = ((u128)f.M * u[i] + hi) >> 64; } if (lo != hi) ripple = true; c = (i128)lo;
      if (f.e) { int below = 0; for (int j = 1; j <= th; j++) below += pre[j]; int t = mod9((i128)(f.M % 9) * (below % 3) + mod9(f.A) - (i128)mod9(c)) % 3; h = (3 - t) % 3; } }
    u64 prev = 0; const int s = f.s; long pop = 0; u128 acc[3] = {0, 0, 0}; int k = 0; bool begun = false; if (th == 0) begun = false;
    for (size_t i = a; i < z; i++) { i128 t = (i128)((u128)f.M * u[i]) + c; u64 x = (u64)t; c = t >> 64;
      if (f.e) { u64 y = x - h; u64 br = x < h; x = y * INV; h = br + (x > T1) + (x > T2); }
      if (begun) { u64 w = s ? prev >> s | x << (64 - s) : prev; o[i - 1] = w; } else { first[th] = x; begun = true; } prev = x; }
    last[th] = prev; if (th == T - 1 && (c != 0 || h != 0)) die("carry left at the top"); (void)pop; (void)acc; (void)k; };
  if (T > 1) { if (f.e) pool->run(sum3); pool->run(work); } else { work(0); }
  if (ripple) die("a carry ran through 6 words");
  for (int th = 0; th < T; th++) { u64 nx = th + 1 < T ? first[th + 1] : 0; o[cut[th + 1] - 1] = f.s ? last[th] >> f.s | nx << (64 - f.s) : last[th]; }
  size_t len = m; while (len > 1 && !o[len - 1]) len--; auto stat = [&](int th) { u128 acc[3] = {0, 0, 0}; long pop = 0; size_t a = len * th / T, z = len * (th + 1) / T; int k = a % 3; for (size_t i = a; i < z; i++) { pop += _mm_popcnt_u64(o[i]); acc[k] += o[i]; if (++k == 3) k = 0; } pops[th] = pop; nine[th] = (int)((acc[0] % 9 + 7 * (acc[1] % 9) + 4 * (acc[2] % 9)) % 9); };
  if (T > 1) pool->run(stat); else stat(0);
  N.pop = 0; N.m9 = 0; for (int th = 0; th < T; th++) N.pop += pops[th], N.m9 = (N.m9 + nine[th]) % 9; N.U.swap(out); N.n = len; }

static const u64 P = (1ull << 61) - 1; // a second book-keeping of b
static u64 mulp(u64 a, u64 c) { return (u64)((u128)a * c % P); }
static u64 modp(i128 x) { i128 r = x % (i128)P; return (u64)(r < 0 ? r + P : r); }
static u64 powp(u64 a, u64 e) { u64 r = 1; for (; e; e >>= 1, a = mulp(a, a)) if (e & 1) r = mulp(r, a); return r; }
static void to_mpz(mpz_class& z, const Num& N) { mpz_import(z.get_mpz_t(), N.n, -1, 8, 0, 0, N.U.data()); }

// ---- check: random starts against plain simulation, through the program itself ----
static int check_all(const string& self) {
  std::mt19937_64 rng(1); static const char* TAILS[] = {"10011110111100111", "1001111011110111", "10011110111110111", "100111101111001"}; int good = 0, bad = 0;
  static const char D[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
  const string dir = "/tmp/levels-check-" + std::to_string(getpid());
  auto start = [&](long b, const string& tail) { string s; for (; b; b /= 62) s = D[b % 62] + s; FILE* f = fopen(dir.c_str(), "w"); fprintf(f, "0 0 0 0 %s - - 0 0 1\n%s\n", tail.c_str(), s.c_str()); fclose(f); };
  auto lines = [&](const string& args) { vector<string> out; FILE* p = popen((self + " " + args).c_str(), "r"); char buf[4096]; while (fgets(buf, sizeof buf, p)) out.push_back(buf); pclose(p); return out; };
  for (int k = 0; k < 12; k++) {
    const long b = 140 + rng() % 90; const string tail = TAILS[k % 6 < 3 ? k % 6 : 3]; vector<Start> st; plain("0011111100" + rep("10111", b) + tail, 400000000, 3, 12, st);
    start(b, tail); map<long, string> want; for (auto& e : st) want[e.b] = e.tail; long hits = 0;
    for (auto& l : lines("1 12 60 " + dir + " 1")) { long lv; unsigned long long v; char t[2000]; if (sscanf(l.c_str(), "L %ld mod %llu type %1999[^\n]", &lv, &v, t) != 3 || !lv || strchr(t, '^')) continue; if ((long)v > st.back().b) break; auto it = want.find(v); (it != want.end() && it->second == t ? good : bad)++; hits++; }
    printf("b = %ld, tail %s: %ld levels compared\n", b, tail.c_str(), hits); }
  start(309237640565, "100111101111001"); bool halt = false; for (auto& l : lines("1 100 60 " + dir)) halt |= l.compare(0, 15, "HALT at level 2") == 0;
  remove(dir.c_str()); printf("%d levels agree, %d differ; the level that halts is %s\n%s\n", good, bad, halt ? "noticed" : "MISSED", !bad && good && halt ? "ALL OK" : "FAILED"); return bad || !good || !halt; }

int main(int argc, char** argv) {
  if (argc < 5) return argc == 2 && string(argv[1]) == "check" ? check_all(argv[0]) : 2; setvbuf(stdout, 0, _IOLBF, 0);
  const long L = atol(argv[2]), print = argc > 5 ? atol(argv[5]) : 0; const double limit = atof(argv[3]); const string ck = argv[4];
  slots = huge<Slot>(SLOTS); edge = huge<u32>(2 * (size_t)MAXNODE); cost = huge<int16_t>(2 * (size_t)MAXNODE); row_of = huge<u32>(MAXNODE); place = huge<u64>(MAXNODE); arena = huge<unsigned char>((size_t)MAXNODE * 40);
  size_t cells = ((size_t)MAXROW + NT * TEMP) * 256; table = huge<u32>(cells); Pool pl; pool = &pl; pl.run([&](int th) { memset(table + cells / 4 * th, 255, cells); }); 
  Rules Q; int t = Q.get({"10011110111110111", "", ""}); long level = 0, counters = 0, digits_read = 0; double before = 0; mpz_class b0 = atol(argv[1]);
  if (FILE* f = fopen(ck.c_str(), "r")) { static char pre[70000], w[64], s[70000]; long num, add, den; if (fscanf(f, "%ld %ld %ld %lf %69999s %63s %69999s %ld %ld %ld\n", &level, &counters, &digits_read, &before, pre, w, s, &num, &add, &den) != 10 || !mpz_inp_str(b0.get_mpz_t(), f, 62)) die("bad checkpoint"); fclose(f);
    Type T; T.pre = pre; if (string(w) != "-") { T.w = w; T.suf = string(s) == "-" ? "" : s; T.num = num; T.add = add; T.den = den; } t = Q.get(T); printf("from level %ld\n", level); }
  Num N; size_t cnt = (mpz_sizeinbase(b0.get_mpz_t(), 2) + 63) / 64; N.U.assign(cnt + 8, 0); mpz_export(N.U.data(), &cnt, -1, 8, 0, 0, b0.get_mpz_t()); N.n = cnt; N.m9 = mpz_fdiv_ui(b0.get_mpz_t(), 9); N.pop = mpz_popcount(b0.get_mpz_t());
  Aff f; u64 res = mpz_class(b0 % mpz_class(std::to_string(P))).get_ui(); const u64 quarter = powp(4, P - 2), twelfth = powp(12, P - 2);
  auto value = [&] { mpz_class z; to_mpz(z, N); u64 am = (u64)(f.A < 0 ? -f.A : f.A), ah = (u64)((f.A < 0 ? -f.A : f.A) >> 64); mpz_class A = (mpz_class(ah) << 64) + mpz_class(am); if (f.A < 0) A = -A; z = z * mpz_class(f.M) + A; mpz_class d = mpz_class(f.e ? 3 : 1) << f.s; if (z % d != 0) die("value is not a whole number"); z /= d; if (mpz_class(z % mpz_class(std::to_string(P))).get_ui() != res) die("RESIDUE CHECK FAILED"); return z; };
  auto save = [&] { mpz_class z = value(); FILE* g = fopen((ck + ".tmp").c_str(), "w"); const Type& T = Q.ty[t]; fprintf(g, "%ld %ld %ld %.0f %s %s %s %ld %ld %ld\n", level, counters, digits_read, before + seconds(), T.pre.c_str(), T.w.empty() ? "-" : T.w.c_str(), T.suf.empty() ? "-" : T.suf.c_str(), T.num, T.add, T.den); mpz_out_str(g, 62, z.get_mpz_t()); fputc('\n', g); if (fclose(g)) die("checkpoint not written"); rename((ck + ".tmp").c_str(), ck.c_str());
    const string pr = ck.substr(0, ck.rfind('/') + 1) + "PROGRESS"; if (FILE* p = fopen((pr + ".tmp").c_str(), "w")) { fprintf(p, "level %ld, %ld counters, %zu digits, %.3g digits read, residue %llu\n", level, counters, mpz_sizeinbase(z.get_mpz_t(), 2), (double)digits_read, (unsigned long long)res); fclose(p); rename((pr + ".tmp").c_str(), pr.c_str()); } };
  St s1, s2; s1.W = rep("100111", 4); settle(s1); s2.W = "111100" + rep("110011", 4) + "1"; settle(s2); long v1 = s1.v, v2 = s2.v; s1.v = s2.v = 0; u32 r1 = row(number(s1, v1), s1, 0), r2 = row(number(s2, v2), s2, 0);
  { St x = s1; std::mt19937_64 g(1); for (int i = 0; i < 64; i++) feed(x, g() & 1); long d = 0; rsync = row(number(x, d), x, 0); }
  map<std::tuple<string, int, int>, End> memo; map<int, long> seen; double next_ck = seconds() + 300, next_line = 0; double tread = 0, tnum = 0, tfin = 0;
  auto line = [&] { printf("level %ld counters %ld bits %zu digits %.3g states %u rows %u simulated %ld walks %ld temp %ld redo %ld ends %zu t=%.0f (read %.0f number %.0f ends %.0f)\n", level, counters, N.n * 64, (double)digits_read, nnodes, nrows, simulated.load(), walks.load(), temps_used.load(), redo, memo.size(), before + seconds(), tread, tnum, tfin); };
  while (level < L && seconds() < limit) {
    if (seconds() > next_ck) { save(); next_ck = seconds() + 300; } if (seconds() > next_line) { line(); next_line = seconds() + 60; }
    if (print && level % print == 0) printf("L %ld mod %s type %s\n", level, mpz_class(value() % 1000000007).get_str().c_str(), Q.ty[t].show().c_str());
    reduce(f); if (f.M >> 48 || f.s > 48) { apply(N, f); f = Aff(); }
    u64 low = low_bits(N, f); int b3 = mod3(N, f), m48 = low & 15; while (m48 % 3 != b3) m48 += 16; double t0 = seconds(); const Rule R = Q.rule(t, m48); tfin += seconds() - t0;
    if (R.kind == R_LIN) { f.A = f.A * R.slope4 + (((i128)R.k4 * (f.e ? 3 : 1)) << f.s); f.M *= R.slope4; f.s += 2; res = mulp((mulp(res, R.slope4) + modp(R.k4)) % P, quarter); t = R.next; seen[t]++; level++; continue; }
    if (R.kind != R_CNT && R.kind != R_NCNT) { save(); line(); printf("%s at level %ld, type %s, b mod 48 = %d %s\n", R.kind == R_HALT ? "HALT" : "UNKNOWN", level, Q.ty[t].show().c_str(), m48, R.note.c_str()); return R.kind == R_HALT ? 0 : 8; }
    // b <- 2b + 4, and U = (b - 6)/4 = V, or U = b/2 - 6 = 2V
    const bool nested = R.kind == R_NCNT; const i128 unit = (i128)(f.e ? 3 : 1) << f.s; Aff g = f; if (nested) { g.A = f.A - 4 * unit; } else { g.A = f.A - unit; g.s += 1; } reduce(g); t0 = seconds(); apply(N, g); tnum += seconds() - t0; res = (2 * res + 4) % P;
    N.U[N.n] = N.U[N.n + 1] = 0; size_t n = N.n * 8 + 8; t0 = seconds(); long sum = nested ? v2 : v1; u32 r = read_digits((unsigned char*)N.U.data(), n, nested ? r2 : r1, sum); tread += seconds() - t0; const long fed = 8 * n; digits_read += fed;
    St a; if (r < MAXROW) a = load(node_of_row[r]); else if (temps[r - MAXROW].node != NONE) a = load(temps[r - MAXROW].node); else a = temps[r - MAXROW].a; a.v = 0; const string word = keyof(a); a = whole(a);
    Aff h; h.M = nested ? 2 : 4; h.A = nested ? 12 : 6; const int b12 = [&] { int q = low_bits(N, h) & 3; while (q % 3 != mod3(N, h)) q += 4; return q; }(); // b mod 12
    const int zr = (int)(((b12 + 1 - fed) % PER + PER) % PER), cr = nested ? b12 : 0; if (N.n < 2 && N.U[0] < (nested ? 125 : 64)) die("too small");
    auto key = std::make_tuple(word, zr, nested ? cr : -1); auto it = memo.find(key); if (it == memo.end()) { t0 = seconds(); it = memo.emplace(key, finish(Q, a, zr, cr, nested)).first; tfin += seconds() - t0; } const End& e = it->second;
    if (e.kind != R_LIN) { f = h; save(); line(); printf("%s in counter level %ld (%s), word %s, zr %d cr %d %s\n", e.kind == R_HALT ? "HALT" : "UNKNOWN", level, nested ? "nested" : "plain", word.c_str(), zr, cr, e.note.c_str()); return e.kind == R_HALT ? 0 : 8; }
    // 12 b' = 12 b + 60 V + 12 small + sz (z - BASE - zr) + sc (b - BASE - cr),  z = b + 1 - fed
    const long small = sum + a.v + e.v - N.pop - (nested ? 1 : 0); const long B1 = 12 + e.sz + e.sc; f = Aff(); f.M = nested ? 2 * B1 + 30 : 4 * B1 + 60; f.A = (i128)B1 * (nested ? 12 : 6) + (i128)12 * small + (i128)e.sz * (1 - fed - BASE - zr) - (i128)e.sc * (nested ? BASE + cr : 0); f.s = 2; f.e = 1;
    { // the same modulo P, from b itself
      u64 V = nested ? mulp((res + P - 12) % P, quarter) : mulp((res + P - 6) % P, quarter); u64 x = (mulp(res, 12) + mulp(V, 60) + modp((i128)12 * small)) % P; x = (x + mulp(e.sz, (res + modp((i128)1 - fed - BASE - zr)) % P)) % P; if (nested) x = (x + mulp(e.sc, (res + modp(-(i128)BASE - cr)) % P)) % P; res = mulp(x, twelfth); }
    t = e.next; seen[t]++; level++; counters++; }
  save(); line(); printf("no halt so far\n"); for (auto& e : seen) printf("%10ld %s\n", e.second, Q.ty[e.first].show().c_str()); return 3; }
