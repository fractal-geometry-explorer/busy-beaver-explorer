// The run of zeros Z of 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB--- through many phases at once.
// While a counter runs, Z is odd and a phase is Z -> 3(Z+1)/2 (Z = 1 mod 4) or 3(Z-1)/2 (Z = 3 mod 4, a tick).
// With Z = 2Y + 1 that is Y -> (3Y+2)/2 (Y even) or (3Y-1)/2 (Y odd), so k phases depend on the low k bits of Y:
// Y = 2^k H + L goes to 3^k H + r(L), and r(L) and the number of ticks come from halving k.
// Commands on stdin: "set Z", "mod M", "jump T" (go on until exactly T ticks are used; prints the phases),
// "affine C" (Z -> (3Z + C)/2), "bits", "low" (Z mod 10^30).  Driven by py/blockiter.py; the same blocks are
// proved equal to single phases in lean/BlockJump.lean (`blk_eq`).
// Build: g++ -O2 -o zblocks zblocks.cpp -lgmpxx -lgmp   (add -DUSE_FLINT ... -lflint for FLINT's faster FFT)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>
#ifdef USE_FLINT                                   // FLINT's FFT is several times faster than GMP's on huge numbers
#include <flint/flint.h>
#include <flint/mpn_extras.h>
#endif
static void mul(mpz_class &r, const mpz_class &a, const mpz_class &b) {   // r = a b, for a, b >= 0, r not a or b
#ifdef USE_FLINT
  size_t n = mpz_size(a.get_mpz_t()), m = mpz_size(b.get_mpz_t());
  if (n > 500 && m > 500) {
    mp_ptr p = mpz_limbs_write(r.get_mpz_t(), n + m);
    mp_srcptr x = mpz_limbs_read(a.get_mpz_t()), y = mpz_limbs_read(b.get_mpz_t());
    if (n >= m) flint_mpn_mul(p, x, n, y, m); else flint_mpn_mul(p, y, m, x, n);
    mpz_limbs_finish(r.get_mpz_t(), n + m);
    return;
  }
#endif
  mpz_mul(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
}
static std::vector<mpz_class> pw3;                // 3^(2^i)
static const int LEAF = 5;                        // 32 phases at the leaves
static const mpz_class &p3(int i) {
  while ((int)pw3.size() <= i) {
    mpz_class q = 3;
    if (!pw3.empty()) mul(q, pw3.back(), pw3.back());
    pw3.push_back(q);
  }
  return pw3[i];
}
static uint8_t tc[256];                          // 8 phases on the low byte L: 3^8 H + tr[L], tc[L] ticks
static uint32_t tr[256];
static void init() {
  for (int l = 0; l < 256; l++) {
    uint64_t y = l; int c = 0;
    for (int i = 0; i < 8; i++) { if (y & 1) { y = (3 * y - 1) / 2; c++; } else y = (3 * y + 2) / 2; }
    tr[l] = (uint32_t)y; tc[l] = c;
  }
}
// low 2^i bits L (0 <= L < 2^(2^i)) -> r, returns ticks
static uint64_t go(mpz_class &r, const mpz_class &L, int i) {
  if (i == LEAF) {
    uint64_t y = mpz_get_ui(L.get_mpz_t()); uint64_t c = 0;
    for (int q = 0; q < 4; q++) { c += tc[y & 255]; y = 6561 * (y >> 8) + tr[y & 255]; }
    r = (unsigned long)y; return c;
  }
  unsigned long h = 1ul << (i - 1);
  mpz_class a, m; uint64_t c;
  mpz_fdiv_r_2exp(a.get_mpz_t(), L.get_mpz_t(), h);
  c = go(m, a, i - 1);
  mpz_fdiv_q_2exp(a.get_mpz_t(), L.get_mpz_t(), h);
  mul(r, a, p3(i - 1));
  m += r;
  mpz_fdiv_r_2exp(a.get_mpz_t(), m.get_mpz_t(), h);
  mpz_class s; c += go(s, a, i - 1);
  mpz_fdiv_q_2exp(a.get_mpz_t(), m.get_mpz_t(), h);
  mpz_realloc2(m.get_mpz_t(), 0);
  mul(r, a, p3(i - 1));
  r += s;
  return c;
}
int main() {
  init();
#ifdef USE_FLINT
  flint_set_num_threads(getenv("THREADS") ? atoi(getenv("THREADS")) : 1);
#endif
  mpz_class Z, Y, t, r;
  std::string cmd;
  while (std::cin >> cmd) {
    if (cmd == "set") { std::cin >> Z; puts("ok"); }
    else if (cmd == "mod") { unsigned long m; std::cin >> m; printf("%lu\n", mpz_fdiv_ui(Z.get_mpz_t(), m)); }
    else if (cmd == "affine") { long c; std::cin >> c; Z *= 3; if (c >= 0) Z += c; else Z -= (unsigned long)-c;
      if (mpz_odd_p(Z.get_mpz_t())) { puts("odd"); return 1; } Z >>= 1; puts("ok"); }
    else if (cmd == "bits") printf("%zu\n", mpz_sizeinbase(Z.get_mpz_t(), 2));
    else if (cmd == "low") { mpz_class m; mpz_ui_pow_ui(m.get_mpz_t(), 10, 30); m = Z % m; std::cout << m << "\n"; }
    else if (cmd == "jump") {
      uint64_t T, ph = 0; std::cin >> T;
      if (!mpz_odd_p(Z.get_mpz_t())) { puts("even"); return 1; }
      Y = Z >> 1; Z = 0;
      while (T >= 32) {
        int i = 63 - __builtin_clzll(T);
        unsigned long k = 1ul << i;
        mpz_fdiv_r_2exp(t.get_mpz_t(), Y.get_mpz_t(), k);
        uint64_t c = go(r, t, i);
        mpz_fdiv_q_2exp(t.get_mpz_t(), Y.get_mpz_t(), k);
        mul(Y, t, p3(i));
        Y += r; T -= c; ph += k;
      }
      while (T) {                                 // the last few phases on the low 32 bits
        uint64_t y = mpz_fdiv_ui(Y.get_mpz_t(), 1ul << 32), p = 1; int k = 0;
        while (T && k < 32) { if (y & 1) { y = (3 * y - 1) / 2; T--; } else y = (3 * y + 2) / 2; k++; p *= 3; }
        mpz_fdiv_q_2exp(Y.get_mpz_t(), Y.get_mpz_t(), 32);
        // Y = 2^32 H + low -> 3^k 2^(32-k) H + y
        mpz_mul_ui(Y.get_mpz_t(), Y.get_mpz_t(), p); mpz_mul_2exp(Y.get_mpz_t(), Y.get_mpz_t(), 32 - k);
        Y += (unsigned long)y; ph += k;
      }
      Z = 2 * Y + 1;
      printf("%lu\n", ph);
    }
    fflush(stdout);
  }
}
