// All base-3 digits of 2^K for K up to 6.8*10^10, and questions about them (used by symjoints.py; see README.md).
//
//   g++ -O3 -march=native -fopenmp -o pow3 pow3.cpp
//   ./pow3 build DIR K      squares its way up from a small power; writes DIR/digits.K (64-bit words, 40 digits each, lowest
//                           first). K = 6.45*10^10: 8.2 GB of memory for the result, 35 GB of disk while the last square runs.
//   ./pow3 serve FILE K     loads the digits (T = 2^K) and answers lines on stdin:
//       r J                 T := 2^J * T (J <= 60)
//       w A B C S LIM       V = (A*T + B) / (C * 3^S), an exact quotient, C prime to 3, 0 < A < 2^124, |B| < 2^120. Looks wipe V (its lowest LIM
//                           digits, or all if LIM = -1): prints their number, what is carried on, and to which digit
//       h J                 the word number J of T
//
// Squares: digits in base 3^20, convolution mod two 61-bit primes, length 8 * L; the 8 residues mod x^L - c are worked one by one
// in memory and kept on disk. Every power is checked against 2^K modulo three other 61-bit primes.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <chrono>
#include <fcntl.h>
#include <unistd.h>
#include <omp.h>
#include <immintrin.h>
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned __int128 u128; typedef __int128 i128;
static const u64 B20 = 3486784401ULL, B40 = B20 * B20;     // 3^20, 3^40 < 2^64
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static void die(const char *s) { perror(s); exit(1); }
static u64 mulm(u64 a, u64 b, u64 p) { return (u128)a * b % p; }
static u64 powm(u64 a, u64 e, u64 p) { u64 r = 1; for (; e; e >>= 1, a = mulm(a, a, p)) if (e & 1) r = mulm(r, a, p); return r; }
static bool prime(u64 n) {
  if (n < 2) return false;
  for (u64 q : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) if (n % q == 0) return n == q;
  u64 d = n - 1; int s = 0; while (!(d & 1)) d >>= 1, s++;
  for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
    u64 x = powm(a, d, n); if (x == 1 || x == n - 1) continue;
    int i = 1; for (; i < s; i++) { x = mulm(x, x, n); if (x == n - 1) break; }
    if (i == s) return false;
  }
  return true;
}

// ---- transforms: a block with number s stands for the residues mod x^size - rot(s)^2; it splits into 2s and 2s+1 ----
struct Ntt {
  u64 p, ni, r2; std::vector<u64> bit, ibit;      // rot(s) is the product of bit[i] over the bits i of s (Montgomery form)
  u64 red(u128 x) const { u64 q = (u64)x * ni; int64_t r = (int64_t)(x >> 64) - (int64_t)(((u128)q * p) >> 64); return r < 0 ? r + p : r; }
  u64 mul(u64 a, u64 b) const { return red((u128)a * b); }
  u64 to(u64 a) const { return mul(a, r2); }
  u64 add(u64 a, u64 b) const { a += b; return a >= p ? a - p : a; }
  u64 sub(u64 a, u64 b) const { return a >= b ? a - b : a + p - b; }
  explicit Ntt(u64 P) : p(P) {
    ni = 1; for (int i = 0; i < 6; i++) ni *= 2 - p * ni;
    r2 = (u64)(((u128)-1) % p) + 1; if (r2 == p) r2 = 0;
    u64 g = 2; while (powm(g, (p - 1) / 2, p) != p - 1) g++;
    // rot(1)^2 = -1, rot(2s)^2 = rot(s)
    for (int i = 0; i < 40; i++) { if ((p - 1) >> (i + 2) << (i + 2) != p - 1) break; u64 w = powm(g, (p - 1) >> (i + 2), p); bit.push_back(to(w)); ibit.push_back(to(powm(w, p - 2, p))); }
  }
  u64 rot(u64 s, bool inv = false) const { u64 r = to(1); for (int i = 0; s; i++, s >>= 1) if (s & 1) r = mul(r, (inv ? ibit : bit)[i]); return r; }

  void fwd(u64 *a, int lg, u64 s) const {         // one block of size 2^lg
    if (lg > 17) {
      size_t h = (size_t)1 << (lg - 2); u64 r = rot(s), r1 = rot(2 * s), r3 = rot(2 * s + 1);
      #pragma omp parallel for schedule(static) if (lg > 20)
      for (size_t c = 0; c < h; c += 4096) for (size_t i = c; i < std::min(h, c + 4096); i++) {
        u64 a0 = a[i], a1 = a[i + h], a2 = mul(a[i + 2 * h], r), a3 = mul(a[i + 3 * h], r);
        u64 x = add(a0, a2), y = mul(add(a1, a3), r1), z = sub(a0, a2), w = mul(sub(a1, a3), r3);
        a[i] = add(x, y); a[i + h] = sub(x, y); a[i + 2 * h] = add(z, w); a[i + 3 * h] = sub(z, w);
      }
      #pragma omp parallel for schedule(dynamic) if (lg > 20 && lg <= 24)
      for (int j = 0; j < 4; j++) fwd(a + j * h, lg - 2, 4 * s + j);
      return;
    }
    for (int l = lg - 1; l >= 0; l--) {
      size_t h = (size_t)1 << l, n = (size_t)1 << (lg - 1 - l); u64 base = s * n, r = rot(base);
      for (size_t k = 0; k < n; k++) {
        u64 *q = a + (k << (l + 1));
        for (size_t i = 0; i < h; i++) { u64 x = q[i], y = mul(q[i + h], r); q[i] = add(x, y); q[i + h] = sub(x, y); }
        if (k + 1 < n) r = mul(r, up[__builtin_ctzll(~k)]);
      }
    }
  }
  void inv(u64 *a, int lg, u64 s) const {
    if (lg > 17) {
      size_t h = (size_t)1 << (lg - 2); u64 r = rot(s, 1), r1 = rot(2 * s, 1), r3 = rot(2 * s + 1, 1);
      #pragma omp parallel for schedule(dynamic) if (lg > 20 && lg <= 24)
      for (int j = 0; j < 4; j++) inv(a + j * h, lg - 2, 4 * s + j);
      #pragma omp parallel for schedule(static) if (lg > 20)
      for (size_t c = 0; c < h; c += 4096) for (size_t i = c; i < std::min(h, c + 4096); i++) {
        u64 b0 = a[i], b1 = a[i + h], b2 = a[i + 2 * h], b3 = a[i + 3 * h];
        u64 x = add(b0, b1), y = mul(sub(b0, b1), r1), z = add(b2, b3), w = mul(sub(b2, b3), r3);
        a[i] = add(x, z); a[i + h] = add(y, w); a[i + 2 * h] = mul(sub(x, z), r); a[i + 3 * h] = mul(sub(y, w), r);
      }
      return;
    }
    for (int l = 0; l < lg; l++) {
      size_t h = (size_t)1 << l, n = (size_t)1 << (lg - 1 - l); u64 r = rot(s * n, 1);
      for (size_t k = 0; k < n; k++) {
        u64 *q = a + (k << (l + 1));
        for (size_t i = 0; i < h; i++) { u64 x = q[i], y = q[i + h]; q[i] = add(x, y); q[i + h] = mul(sub(x, y), r); }
        if (k + 1 < n) r = mul(r, iup[__builtin_ctzll(~k)]);
      }
    }
  }
  std::vector<u64> up, iup;                       // up[i]: bit i comes, bits 0..i-1 go
  void prep() {
    u64 a = to(1), b = a;
    for (size_t i = 0; i < bit.size(); i++) { up.push_back(mul(bit[i], a)); iup.push_back(mul(ibit[i], b)); a = mul(a, ibit[i]); b = mul(b, bit[i]); }
  }
};
static std::vector<Ntt> F;
static void primes() { for (u64 k = ((u64)1 << 61) >> 33; F.size() < 2; k--) { u64 p = (k << 33) + 1; if (prime(p)) { F.emplace_back(p); F.back().prep(); } } }

static u64 residue(const std::vector<u32> &a, u64 p) {
  size_t n = a.size(); int T = omp_get_max_threads(); std::vector<u64> r(T); size_t ch = n / T + 1;
  #pragma omp parallel for
  for (int t = 0; t < T; t++) { u64 v = 0; for (size_t i = std::min(n, (t + 1) * ch); i > t * ch; i--) v = ((u128)v * B20 + a[i - 1]) % p; r[t] = v; }
  u64 v = 0, s = powm(B20 % p, ch, p); for (int t = T; t-- > 0;) v = (mulm(v, s, p) + r[t]) % p;
  return v;
}
static void rd(int fd, void *b, size_t n, size_t off) { char *q = (char *)b; while (n) { ssize_t k = pread(fd, q, n, off); if (k <= 0) die("read"); q += k; off += k; n -= k; } }
static void wr(int fd, const void *b, size_t n, size_t off) { const char *q = (const char *)b; while (n) { ssize_t k = pwrite(fd, q, n, off); if (k <= 0) die("write"); q += k; off += k; n -= k; } }

static void square(std::vector<u32> &a, int twice, const std::string &dir) {
  size_t n = a.size(), out = 2 * n; int lg = 12; while (((size_t)8 << lg) < out) lg++;
  size_t L = (size_t)1 << lg; bool disk = lg > 24; double t0 = now();
  std::vector<std::vector<u64>> mem(disk ? 0 : 16); int fd[16];
  { std::vector<u64> f(L);
    for (int j = 0; j < 2; j++) for (int i = 0; i < 8; i++) {
      const Ntt &t = F[j]; u64 c = t.mul(t.rot(i), t.rot(i)), pw[8]; pw[0] = t.to(t.to(1)); for (int q = 1; q < 8; q++) pw[q] = t.mul(pw[q - 1], c);
      #pragma omp parallel for schedule(static)
      for (size_t x = 0; x < L; x++) { u64 v = 0; for (int q = 0; x + q * L < n; q++) v = t.add(v, t.mul(a[x + q * L], pw[q])); f[x] = v; }
      t.fwd(f.data(), lg, i);
      #pragma omp parallel for schedule(static)
      for (size_t x = 0; x < L; x++) f[x] = t.mul(f[x], f[x]);
      t.inv(f.data(), lg, i);
      int id = 8 * j + i;
      if (disk) {
        std::string nm = dir + "/part" + std::to_string(id); fd[id] = open(nm.c_str(), O_RDWR | O_CREAT | O_TRUNC, 0644); if (fd[id] < 0) die("open"); unlink(nm.c_str());
        #pragma omp parallel for
        for (int k = 0; k < 64; k++) wr(fd[id], f.data() + L / 64 * k, L / 64 * 8, L / 64 * 8 * k);
      } else mem[id] = f;
      if (disk) fprintf(stderr, "  part %d of 16, %.0f s\n", id + 1, now() - t0);
    } }
  a.clear(); a.shrink_to_fit(); a.resize(8 * L);
  const size_t C = (size_t)1 << 12 << (lg > 20 ? 8 : 0); size_t nc = L / C; std::vector<u128> car(8 * nc);
  const Ntt &t0_ = F[0], &t1 = F[1]; u64 p0 = t0_.p, p1 = t1.p, i01 = t1.to(powm(p0 % p1, p1 - 2, p1));
  u64 fac[2]; for (int j = 0; j < 2; j++) fac[j] = powm(8 * L % F[j].p, F[j].p - 2, F[j].p);     // not in Montgomery form, so that the product leaves it
  u64 ir[2][8]; for (int j = 0; j < 2; j++) for (int s = 0; s < 8; s++) ir[j][s] = F[j].rot(s, 1);
  #pragma omp parallel for schedule(dynamic)
  for (size_t c = 0; c < nc; c++) {
    static thread_local std::vector<u64> buf; buf.resize(16 * C);
    for (int id = 0; id < 16; id++) if (disk) rd(fd[id], &buf[id * C], C * 8, c * C * 8); else memcpy(&buf[id * C], &mem[id][c * C], C * 8);
    for (int j = 0; j < 2; j++) { const Ntt &t = F[j]; u64 *q = &buf[8 * j * C];
      for (int l = 0; l < 3; l++) for (int s = 0; s < 4 >> l; s++) for (int h = 0; h < 1 << l; h++) {
        u64 *x = q + ((s << (l + 1)) + h) * C, *y = x + ((size_t)C << l), r = ir[j][s];
        for (size_t i = 0; i < C; i++) { u64 u = x[i], v = y[i]; x[i] = t.add(u, v); y[i] = t.mul(t.sub(u, v), r); }
      }
      for (size_t i = 0; i < 8 * C; i++) q[i] = t.mul(q[i], fac[j]);
    }
    for (int q = 0; q < 8; q++) { u128 k = 0; u32 *o = &a[q * L + c * C];
      for (size_t i = 0; i < C; i++) {
        u64 x = buf[q * C + i], y = buf[(8 + q) * C + i]; u64 d = t1.mul(t1.sub(y, x % p1), i01);
        k += ((u128)d * p0 + x) << twice;
        u64 hi = (u64)(k >> 64), lo = (u64)k; u64 q1 = hi / B20, rr = hi % B20; u128 m = ((u128)rr << 32) | (lo >> 32); u64 q2 = (u64)m / B20; rr = (u64)m % B20;
        u64 z = (rr << 32) | (u32)lo; o[i] = z % B20; k = ((u128)q1 << 64) + ((u128)q2 << 32) + z / B20;
      }
      car[q * nc + c] = k;
    }
  }
  for (int id = 0; disk && id < 16; id++) close(fd[id]);
  u128 k = 0;
  for (size_t c = 0; c < 8 * nc; c++) {           // the carries from one stretch into the next (they die out at once)
    u32 *o = &a[c * C]; for (size_t i = 0; i < C && k; i++) { k += o[i]; o[i] = (u32)(k % B20); k /= B20; }
    k += car[c];
  }
  if (k) { fprintf(stderr, "overflow\n"); exit(1); }
  size_t m = a.size(); while (m && !a[m - 1]) m--; a.resize(m);
}
static const u64 CHK[3] = {2305843009213693951ULL, 2305843009213693921ULL, 2305843009213693907ULL};
static int build(const std::string &dir, u64 K) {
  primes(); int sh = 0; while ((K >> sh) > 60) sh++;
  std::vector<u32> a; for (u64 v = (u64)1 << (K >> sh); v; v /= B20) a.push_back(v % B20);
  double t0 = now();
  while (sh--) {
    square(a, (K >> sh) & 1, dir); u64 e = K >> sh;
    for (u64 p : CHK) if (residue(a, p) != powm(2, e, p)) { fprintf(stderr, "WRONG at 2^%lu\n", e); return 1; }
    if (a.size() > 1000000) fprintf(stderr, "2^%lu: %zu words, checked, %.0f s\n", e, a.size(), now() - t0);
  }
  std::string nm = dir + "/digits." + std::to_string(K); FILE *f = fopen((nm + ".tmp").c_str(), "wb"); if (!f) die("open");
  std::vector<u64> b(1 << 20);
  for (size_t i = 0; i < a.size(); i += 2 * b.size()) { size_t k = 0; for (; k < b.size() && i + 2 * k < a.size(); k++) b[k] = a[i + 2 * k] + (i + 2 * k + 1 < a.size() ? a[i + 2 * k + 1] * B20 : 0); if (fwrite(b.data(), 8, k, f) != k) die("write"); }
  if (fclose(f) || rename((nm + ".tmp").c_str(), nm.c_str())) die("close");
  fprintf(stderr, "written, %.0f s\n", now() - t0); return 0;
}

// ---- questions ----
static std::vector<u64> T;
// x = q * B40 + r for x < 2^64 * B40, with the reciprocal of B40 (Moeller, Granlund: Improved division by invariant integers)
static const u64 RB = (u64)(~(u128)0 / B40 - ((u128)1 << 64));
static inline void divB(u128 x, u64 &q, u64 &r) {
  u64 hi = (u64)(x >> 64), lo = (u64)x; u128 m = (u128)RB * hi + x; q = (u64)(m >> 64) + 1; r = lo - q * B40;
  if (r > (u64)m) { q--; r += B40; }
  if (__builtin_expect(r >= B40, 0)) { q++; r -= B40; }
}
struct Go { uint8_t c, n; }; static std::vector<Go> tab;   // carry and 10 digits -> new carry, looks
static int step(int c, int d, u64 &n) { d += c; if (d % 3 == 1) { n += 2; return d / 3; } if (d % 3 == 2) { n++; return d / 3 + 4; } return d / 3; }
static const int E10 = 59049, SS = 8;
static void table() { tab.resize(SS * E10); for (int c = 0; c < SS; c++) for (int v = 0; v < E10; v++) { int s = c, w = v; u64 n = 0; for (int i = 0; i < 10; i++) { s = step(s, w % 3, n); w /= 3; } if (s >= SS) exit(9); tab[c * E10 + v] = {(uint8_t)s, (uint8_t)n}; } }
static inline void word(u64 w, int &c, u64 &n) {
  u32 lo = w % B20, hi = w / B20;
  for (u32 v : {lo % E10, lo / E10, hi % E10, hi / E10}) { Go g = tab[c * E10 + v]; c = g.c; n += g.n; }
}
static u64 invB(u64 c) { i128 a = B40, b = c, x = 0, y = 1; while (b) { i128 q = a / b, r = a % b; a = b; b = r; r = x - q * y; x = y; y = r; } x %= (i128)B40; if (x < 0) x += B40; return (u64)x; }
// the words of U = A*T + B; carries cross a border between stretches: found by starting 6 words early, checked at the end
struct Carry { i128 a; u64 b, c; bool operator!=(const Carry &o) const { return a != o.a || b != o.b || c != o.c; } };
static void wipe(u128 Afull, i128 Bc, u64 C, int S, long long lim) {
  const int W = 6; size_t n = T.size() + 6; int P = W * omp_get_max_threads(); size_t ch = n / P + 1;
  long long total = lim < 0 ? (long long)n * 40 : lim + S; if (total > (long long)n * 40) total = (long long)n * 40;
  const u64 A = Afull < ((u128)1 << 62) ? (u64)Afull : (u64)(Afull % B40), A1 = (u64)((Afull - A) / B40);     // A1 * B40 + A
  std::vector<Carry> cin(P + 1), cout(P + 1); std::vector<u64> rem(P + 1), bout(P + 1);
  auto Tw = [&](size_t i) -> u64 { return i < T.size() ? T[i] : 0; };
  auto next = [&](size_t i, Carry &k) -> u64 {
    u128 y = (u128)A * Tw(i); u64 r;
    if (k.a >= 0) { u64 q; divB(y + (u128)k.a, q, r); k.a = q; }        // A * T < B40^2, and k.a < B40 except at the bottom
    else { i128 x = (i128)y + k.a, m = x % (i128)B40; if (m < 0) m += B40; k.a = (x - m) / (i128)B40; r = (u64)m; }
    if (A1) { u64 q, z; divB((u128)A1 * (i ? Tw(i - 1) : 0) + k.b, q, z); k.b = q; u128 w = (u128)r + z + k.c; k.c = w >= B40; r = (u64)(k.c ? w - B40 : w); }
    return r;
  };
  auto begin = [&](int t) -> Carry { size_t s = t * ch; Carry k{s < 6 ? Bc : 0, 0, 0}; for (size_t i = s < 6 ? 0 : s - 6; i < s; i++) next(i, k); return k; };
  u64 ci = C > 1 ? invB(C) : 1;
  if (C > 1) {
    #pragma omp parallel for
    for (int t = 0; t < P; t++) { Carry k = begin(t); u64 v = 0, w = 1; for (size_t i = t * ch; i < std::min(n, (t + 1) * ch); i++) { u64 u = next(i, k); v = (v + (u128)(u % C) * w) % C; w = (u128)w * (B40 % C) % C; } rem[t] = v; }
  }
  // borrow into stretch t: b * B40^s = -(U mod B40^s) mod C
  std::vector<u64> bin(P + 1); { u64 low = 0, w = 1, wc = C > 1 ? powm(B40 % C, ch, C) : 0;
    for (int t = 0; t < P; t++) { if (C > 1) { // inverse of w mod C
          i128 a = C, b = w, x = 0, y = 1; while (b) { i128 q = a / b, r = a % b; a = b; b = r; r = x - q * y; x = y; y = r; } x %= (i128)C; if (x < 0) x += C;
          bin[t] = (u64)((u128)((C - low) % C) * (u64)x % C); low = (low + (u128)rem[t] * w) % C; w = (u128)w * wc % C; } }
    if (low) { printf("error not an exact quotient\n"); return; } }
  // each thread works on W stretches in turn, because a word has to wait for the carry of the one before it
  struct Seg { size_t i, e; Carry k; u64 b; int c[SS]; u64 m[SS], shift[SS]; };
  std::vector<Seg> g(P); size_t full = total / 40; int part = total % 40;
  auto quotient = [&](Seg &x) -> u64 {
    u64 u = next(x.i++, x.k); if (C == 1) return u;
    u64 d = u >= x.b ? u - x.b : u + (B40 - x.b), w, z; divB((u128)d * ci, z, w); u64 rr; divB((u128)w * C + x.b - u, x.b, rr); return w;
  };
  #pragma omp parallel for schedule(static, 1)
  for (int q = 0; q < P / W; q++) {
    Seg *x = &g[q * W]; size_t common = n;
    for (int j = 0; j < W; j++) { int t = q * W + j; Seg &y = x[j];
      y.i = std::min(n, t * ch); y.e = std::min(n, (t + 1) * ch); y.k = cin[t] = begin(t); y.b = bin[t];
      for (int s = 0; s < SS; s++) y.c[s] = t ? s : 0, y.m[s] = y.shift[s] = 0;
      size_t stop = std::min(y.e, full); bool eq = t == 0;
      while (!eq && y.i < stop) { u64 w = quotient(y); eq = true; for (int s = 0; s < SS; s++) { word(w, y.c[s], y.m[s]); eq &= y.c[s] == y.c[0]; } }
      if (eq) for (int s = 0; s < SS; s++) y.shift[s] = y.m[s] - y.m[0]; 
      else for (int s = 0; s < SS; s++) y.shift[s] = ~0ULL;        // never met: only possible when nothing is left
      common = std::min(common, stop > y.i ? stop - y.i : 0);
    }
    for (size_t r = 0; r < common; r++) for (int j = 0; j < W; j++) word(quotient(x[j]), x[j].c[0], x[j].m[0]);
    for (int j = 0; j < W; j++) { Seg &y = x[j]; size_t stop = std::min(y.e, full); bool met = y.shift[0] != ~0ULL;
      while (y.i < stop) word(quotient(y), y.c[0], y.m[0]);
      if (met) for (int s = 1; s < SS; s++) y.c[s] = y.c[0], y.m[s] = y.m[0] + y.shift[s];
      if (y.i < y.e && y.i == full && part) { u64 w = quotient(y); for (int s = 0; s < SS; s++) { u64 v = w; for (int d = 0; d < part; d++) { y.c[s] = step(y.c[s], v % 3, y.m[s]); v /= 3; } } }
      while (y.i < y.e) quotient(y);
      cout[q * W + j] = y.k; bout[q * W + j] = y.b;
    }
  }
  for (int t = 0; t + 1 < P; t++) if (cout[t] != cin[t + 1] || bout[t] != bin[t + 1]) { printf("error carries do not match\n"); return; }
  if (cout[P - 1] != Carry{0, 0, 0} || bout[P - 1]) { printf("error a number that is too long\n"); return; }
  int c = 0; u64 cnt = 0; for (int t = 0; t < P; t++) { cnt += g[t].m[c]; c = g[t].c[c]; }
  printf("%lu %d %lld\n", cnt, c, total - S);
}
static i128 rdi(const char *s) { bool g = *s == '-'; if (g) s++; i128 v = 0; for (; *s; s++) v = v * 10 + (*s - '0'); return g ? -v : v; }
int main(int c, char **v) {
  if (c == 4 && !strcmp(v[1], "build")) return build(v[2], strtoull(v[3], 0, 10));
  if (c == 4 && !strcmp(v[1], "serve")) {
    table(); u64 K = strtoull(v[3], 0, 10); int fd = open(v[2], O_RDONLY); if (fd < 0) die("open"); size_t n = lseek(fd, 0, SEEK_END) / 8; T.reserve(n + 64); T.resize(n);
    #pragma omp parallel for
    for (size_t i = 0; i < n; i += 1 << 20) rd(fd, &T[i], std::min(n - i, (size_t)1 << 20) * 8, i * 8);
    int T_ = omp_get_max_threads(); size_t ch = n / T_ + 1; std::vector<u64> r(T_);
    for (u64 p : CHK) {
      #pragma omp parallel for
      for (int t = 0; t < T_; t++) { u64 x = 0; for (size_t i = std::min(n, (t + 1) * ch); i > t * ch; i--) x = ((u128)x * B40 + T[i - 1]) % p; r[t] = x; }
      u64 x = 0, s = powm(B40 % p, ch, p); for (int t = T_; t-- > 0;) x = (mulm(x, s, p) + r[t]) % p;
      if (x != powm(2, K, p)) { printf("error wrong digits\n"); return 1; }
    }
    printf("ready %zu\n", n); fflush(stdout);
    char op[8], a[64], b[64]; unsigned long long A, C; int S; long long lim;
    while (scanf("%7s", op) == 1) {
      if (*op == 'w') { if (scanf("%63s %63s %llu %d %lld", a, b, &C, &S, &lim) != 5) return 2; wipe((u128)rdi(a), rdi(b), C, S, lim); }
      else if (*op == 'h') { if (scanf("%llu", &A) != 1) return 2; printf("%lu\n", A < T.size() ? T[A] : 0); }
      else if (*op == 'r') { if (scanf("%llu", &A) != 1) return 2; u64 k = 0; for (size_t i = 0; i < T.size(); i++) { u64 q, r; divB(((u128)T[i] << A) + k, q, r); T[i] = r; k = q; } if (k) T.push_back(k); printf("ok %zu\n", T.size()); }
      fflush(stdout);
    }
    return 0;
  }
  fprintf(stderr, "usage: pow3 build DIR K | pow3 serve FILE K\n"); return 2;
}
