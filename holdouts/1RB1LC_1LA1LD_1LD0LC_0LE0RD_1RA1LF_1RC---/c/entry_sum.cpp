// The exact sum of the first n entries pushed, for one or more n (increasing), for py/far_halt.py.
//   g++ -O2 -o entry_sum entry_sum.cpp -lgmp && ./entry_sum A 272334777       writes S_A_272334777.bin (mpz_out_raw), 8 s
// Every push is f T + c with f = 1 or 3, T the sum of all entries so far and c a small number (below 2^127), so
// T_n / 2^bits(n) is the sum of c_i / 2^bits(i), with bits(i) the number of doublings up to push i.  The terms are added into
// one long fixed-point number (positive and negative ones apart).  The same sum modulo 2^61 - 1 is computed beside it by the
// plain recursion, and compared.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <gmp.h>
typedef __int128 I; typedef unsigned __int128 U; typedef long long ll; typedef unsigned long long u64;
const u64 q = (1ull << 61) - 1;
static u64 md(I v) { I r = v % (I)q; return (u64)(r < 0 ? r + q : r); }
I F[180];
static I G(int k) { return F[k] - 2; }
int main(int c, char** v) {
  if (c < 3) return puts("entry_sum START n.."), 1;
  F[0] = 3; F[1] = 5; for (int i = 2; i < 180; i++) F[i] = F[i - 1] + F[i - 2];
  char a = v[1][0]; std::vector<I> b; I x = a == 'A' ? 6 : 5; int j = a == 'E';
  if (a == 'A') b = {3, 6, 12, 28, 53, 309}; else if (a == 'C') b = {4, 4, 12, 26, 49, 287}; else b = {4, 12, 26, 49};
  std::vector<ll> want; for (int i = 2; i < c; i++) want.push_back(atoll(v[i]));
  size_t p = 0, wi = 0; ll W = (ll)(want.back() * 1.6 / 64) + 40, bits = 0, n = 0;
  std::vector<u64> pos(W, 0), neg(W, 0);                         // word k has weight 2^(64 (3 - k))
  auto add = [&](I c0) {                                         // add c0 / 2^bits
    std::vector<u64>& A = c0 < 0 ? neg : pos; U m = c0 < 0 ? -(U)c0 : (U)c0; int r = bits % 64; ll k = 4 + bits / 64;
    u64 w[3] = {r ? (u64)(m << (64 - r)) : 0, (u64)(m >> r), (u64)((m >> r) >> 64)}; unsigned cy = 0;
    for (int i = 0; i < 3 || cy; i++) { U t = (U)A[k - i] + (i < 3 ? w[i] : 0) + cy; A[k - i] = (u64)t; cy = (unsigned)(t >> 64); } };
  u64 mt = 0; I T = 0, used = 0; bool small = true; int zeros = 0;    // mt = T mod q; T itself while it is small
  auto out = [&]() {
    if (wi >= want.size() || want[wi] != n) return;
    mpz_t P, N; mpz_init(P); mpz_init(N); ll K = 8 + bits / 64, fr = (K - 4) * 64;
    mpz_import(P, K, 1, 8, 0, 0, pos.data()); mpz_import(N, K, 1, 8, 0, 0, neg.data()); mpz_sub(P, P, N);
    if (mpz_scan1(P, 0) < (mp_bitcnt_t)(fr - bits)) puts("not an integer"), exit(1);
    mpz_fdiv_q_2exp(P, P, fr - bits);
    if (mpz_fdiv_ui(P, q) != mt) puts("wrong modulo 2^61 - 1"), exit(1);
    char nm[99]; sprintf(nm, "S_%c_%lld.bin", a, n); FILE* f = fopen(nm, "wb"); mpz_out_raw(f, P); fclose(f);
    printf("%s: %zu bits\n", nm, mpz_sizeinbase(P, 2)); mpz_clear(P); mpz_clear(N); wi++; };
  for (I e : b) add(e), T += e, mt = md((I)mt + e), n++, out();
  auto push = [&](int f, I c0) {                                 // the entry f T + c0
    if (small) { I e = f * T + c0; b.push_back(e); T += e; if (T > ((I)1 << 110)) small = false; }
    mt = md((I)(f + 1) * mt + c0); bits += f == 1 ? 1 : 2; add(c0); n++; out(); };
  while (wi < want.size()) {
    if (p >= b.size()) return puts("too far"), 1;
    I e = b[p], g = G(j), d = used - zeros;                      // the queue has the sum T - d
    if (x > g) push(1, x - d), x -= g + 1, j++;
    else if (x == g) push(1, x + F[j + 1] - d), used += e - zeros, zeros = 0, x += e + 2, p++;
    else if (x > 0) push(3, x + g - 2 - 3 * d), x += G(j - 1) + 3, j--;
    else if (e < g) push(3, -2 * e + g - 2 - 3 * d), b[p]++, zeros++, x = G(j - 1) + 2, j--;
    else return puts("a split: not reached before entry 41 is read"), 1; }
}
