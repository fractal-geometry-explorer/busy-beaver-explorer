/* log 2 / log phi, phi the golden ratio, to PREC bits after the point, for py/far_halt.py (FLINT 3).
     gcc -O2 -o log_phi2 log_phi2.c -lflint -lm -lgmp && ./log_phi2 410000000 u.bin 1       about 6 minutes on 4 cores, 5 GB
   Machin-like sums of S(m, n, f) = sum over k of (m/n)^(2k+1) f^k / (2k+1) = atanh(m sqrt(f) / n) / sqrt(f), by binary splitting:
     1:  log 2 = 18 S(1,26,1) - 2 S(1,4801,1) + 8 S(1,8749,1)
         log phi = sqrt 5 (23 S(3,1550,5) + 6 S(25,3499,5) + 13 S(259,26347,5))
     2:  log 2 = 144 S(1,251,1) + 54 S(1,449,1) - 38 S(1,4801,1) + 62 S(1,8749,1)
         log phi = sqrt 5 (30 S(1,2251,5) + 23 S(43,28835,5) + 32 S(5,2781,5) + 19 S(3,518,5))
   Both ways give the same 410,000,000 bits, up to the last 3.  The file holds the number times 2^PREC (fmpz_out_raw). */
#include <flint/arb.h>
#include <flint/fmpz.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static slong prec;
typedef struct { arb_t r, d, t; } S;
static void init(S* s) { arb_init(s->r); arb_init(s->d); arb_init(s->t); }
static void clear(S* s) { arb_clear(s->r); arb_clear(s->d); arb_clear(s->t); }
/* t/d = sum over a <= k < b of (p/q)^(k-a+1) / (2k+1), r/d = (p/q)^(b-a) */
static void split(S* s, ulong p, ulong q, ulong a, ulong b) {
  if (b - a == 1) {
    arb_set_ui(s->d, q); arb_mul_ui(s->d, s->d, 2 * a + 1, prec);
    arb_set_ui(s->r, p); arb_mul_ui(s->r, s->r, 2 * a + 1, prec); arb_set_ui(s->t, p); return; }
  S u; init(&u); split(s, p, q, a, (a + b) / 2); split(&u, p, q, (a + b) / 2, b);
  arb_mul(s->t, s->t, u.d, prec); arb_mul(u.t, s->r, u.t, prec); arb_add(s->t, s->t, u.t, prec);
  arb_mul(s->d, s->d, u.d, prec); arb_mul(s->r, s->r, u.r, prec); clear(&u); }
static void addterm(arb_t sum, slong c, ulong m, ulong n, ulong f) {
  ulong p = f * m * m, q = n * n; S s; arb_t x; init(&s); arb_init(x);
  split(&s, p, q, 0, (ulong)(prec / log2((double)q / p)) + 10);
  arb_div(x, s.t, s.d, prec); arb_mul_ui(x, x, n, prec); arb_div_ui(x, x, m * f, prec);
  arb_addmul_si(sum, x, c, prec); clear(&s); arb_clear(x); }
int main(int c, char** v) {
  if (c < 4) return puts("log_phi2 PREC FILE 1|2"), 1;
  static const slong A[2][8][4] = {{{18, 1, 26, 1}, {-2, 1, 4801, 1}, {8, 1, 8749, 1}, {23, 3, 1550, 5}, {6, 25, 3499, 5}, {13, 259, 26347, 5}},
    {{144, 1, 251, 1}, {54, 1, 449, 1}, {-38, 1, 4801, 1}, {62, 1, 8749, 1}, {30, 1, 2251, 5}, {23, 43, 28835, 5}, {32, 5, 2781, 5}, {19, 3, 518, 5}}};
  prec = atol(v[1]); flint_set_num_threads(4); int w = atoi(v[3]) - 1;
  arb_t l2, lp, y; arb_init(l2); arb_init(lp); arb_init(y);
  for (int i = 0; i < 8 && A[w][i][0]; i++) addterm(A[w][i][3] == 1 ? l2 : lp, A[w][i][0], A[w][i][1], A[w][i][2], A[w][i][3]);
  arb_sqrt_ui(y, 5, prec); arb_mul(lp, lp, y, prec); arb_div(y, l2, lp, prec);
  arb_printn(y, 30, 0); printf(" with %ld correct bits\n", (long)arb_rel_accuracy_bits(y));
  FILE* f = fopen(v[2], "wb"); fmpz_t z; arf_t a; fmpz_init(z); arf_init(a); arf_mul_2exp_si(a, arb_midref(y), prec); arf_get_fmpz(z, a, ARF_RND_NEAR);
  fmpz_out_raw(f, z); fclose(f); return 0; }
