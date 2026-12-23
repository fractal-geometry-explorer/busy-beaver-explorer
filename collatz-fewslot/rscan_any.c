/* rscan_any.c: rscan.c with the target offsets left open. With -V v1,v2,.. it prints every block from the form
   (b, a) to ANY form with exponents A (which must contain 0) and offsets in V: for each r whose exponents fit, the
   slot landing on exponent 0 fixes beta for each choice of its offset, and the other offsets follow.
   Output lines: "H k s r g0,.. B0,..". The rest of this header is rscan.c's.

   rscan.c: complete enumeration of few-slot blocks by the residue r instead of the constant C.

   A block (k, s, C) on the encoding X_i = b_i + 3^{a_i} H is determined by r = 3^{-s} C mod 2^k, 0 <= r < 2^k:
   beta and s are read off the k-step trajectories of x_i = b_i + 3^{a_i} r, and C = 3^s r - 2^k beta.
   So every block of length k (every s, every C, every permutation) is found by trying the 2^k values of r.
   A value r gives a block from (b, a) to (B, A) iff, with y_i = T^k(x_i) and e_i = a_i + u_k(x_i):
     - the e_i are distinct and {e_i} = {s + A_j} for one s,
     - one integer beta has y_i = B_j + 3^{A_j} beta for all i (j the slot with s + A_j = e_i).

   usage: rscan n k [-b b0,..] [-a a0,..] [-B ..] [-A ..] [-p part nparts]
   -p restricts to the r whose lowest chunk (the low k mod 16 bits, or 16 if that is 0) is = part mod nparts.
   prints "H k s r g0,g1,.." per block (exact.py recomputes beta and C exactly and re-checks), then
   "D k part nparts tried hits pass_e" on completion.  Exponents must be < 40, k <= 62.
   Exactness: 16-step tables and signed 128-bit values; main refuses parameters whose values could overflow.
   Speed: the trajectories of r and r + 2^j agree for j steps, so the work is shared level by level and each r
   costs one table lookup per slot.
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
#define MAXN 16
static int n, k; static long long V[64]; static int nV = 0;
static long long b[MAXN], B[MAXN];
static int a[MAXN], A[MAXN];
static i128 pow3[81];
/* tables: after J steps from low J bits l: T^J(l + 2^J q) = ty[l] + 3^{tu[l]} q */
static uint32_t *ty16; static uint8_t *tu16;
static uint32_t *tyj; static uint8_t *tuj; static int J;
static void mk(int steps, uint32_t **ty, uint8_t **tu){
  size_t N = (size_t)1 << steps;
  *ty = malloc(N * sizeof(uint32_t)); *tu = malloc(N);
  for (size_t l = 0; l < N; l++){ uint64_t c = l; int u = 0;
    for (int t = 0; t < steps; t++){ if (c & 1){ c = (3*c+1)/2; u++; } else c /= 2; }
    (*ty)[l] = (uint32_t)c; (*tu)[l] = (uint8_t)u; }
}
static int nlev, lc[8], span, gminA, *gidx; static uint64_t gmaskA, part = 0, nparts = 1, tried = 0, hits = 0, pass = 0;
/* Entering level t, slot i holds base[i] + mult[i] * h, where h is the part of r above the bits fixed so far
   (rfix, sh bits) and mult[i] = 3^{e[i]}. Writing h = l + 2^c h', the next c steps act on the low c bits of
   base + mult * l, by table: the slot becomes ty[L] + 3^{tu[L]} (q + mult h'). */
static void level(int t, const i128 *base, const i128 *mult, const int *e, uint64_t rfix, int sh){
  int c = lc[t]; uint64_t N = (uint64_t)1 << c, mask = N - 1;
  const uint32_t *ty = (c == 16) ? ty16 : tyj; const uint8_t *tu = (c == 16) ? tu16 : tuj;
  i128 v[MAXN], nb[MAXN], nm[MAXN]; int ne[MAXN];
  uint64_t l0 = 0, dl = 1;
  if (t == 0){ l0 = part; dl = nparts; }
  for (int i = 0; i < n; i++) v[i] = base[i] + mult[i] * (i128)l0;
  if (t + 1 < nlev){
    for (uint64_t l = l0; l < N; l += dl){
      for (int i = 0; i < n; i++){ uint64_t L = (uint64_t)v[i] & mask; int uu = tu[L];
        nb[i] = (i128)ty[L] + pow3[uu] * (v[i] >> c); nm[i] = mult[i] * pow3[uu]; ne[i] = e[i] + uu; v[i] += mult[i] * (i128)dl; }
      level(t + 1, nb, nm, ne, rfix | (l << sh), sh + c);
    }
    return;
  }
  /* last level: the odd counts need only the low 64 bits; the exact 128-bit values are formed for the few r
     whose exponents e_i already are a shifted copy of the target exponents */
  uint64_t lo[MAXN], st[MAXN];
  for (int i = 0; i < n; i++){ lo[i] = (uint64_t)v[i]; st[i] = (uint64_t)mult[i] * dl; }
  for (uint64_t l = l0; l < N; l += dl){
    int mn = 1000, mx = -1000, ok = 1; tried++;
    for (int i = 0; i < n; i++){ ne[i] = e[i] + tu[lo[i] & mask];
      if (ne[i] < mn) mn = ne[i];
      if (ne[i] > mx) mx = ne[i];
      if (mx - mn > span){ ok = 0; break; } }
    if (ok){
      uint64_t m = 0; for (int i = 0; i < n; i++) m |= (uint64_t)1 << (ne[i] - mn);
      if (m == gmaskA){
        pass++;
        int s = mn - gminA; int g[MAXN]; i128 y[MAXN]; int i0 = -1;
        if (s >= 0){
          for (int i = 0; i < n; i++){ i128 x = base[i] + mult[i] * (i128)l; uint64_t L = (uint64_t)x & mask;
            y[i] = (i128)ty[L] + pow3[tu[L]] * (x >> c); g[i] = gidx[ne[i] - mn]; if (A[g[i]] == 0) i0 = i; }
          for (int v = 0; v < nV; v++){ i128 beta = y[i0] - V[v]; long long Bt[MAXN]; int good = 1;
            for (int i = 0; i < n && good; i++){ i128 w = y[i] - pow3[A[g[i]]] * beta; int f = 0;
              for (int q = 0; q < nV; q++) if (w == (i128)V[q]){ f = 1; break; }
              if (!f) good = 0; else Bt[g[i]] = (long long)w; }
            if (good){ hits++; printf("H %d %d %llu ", k, s, (unsigned long long)(rfix | (l << sh)));
              for (int i = 0; i < n; i++) printf("%d%s", g[i], i + 1 < n ? "," : " ");
              for (int i = 0; i < n; i++) printf("%lld%s", Bt[i], i + 1 < n ? "," : "\n"); } }
        }
      }
    }
    for (int i = 0; i < n; i++) lo[i] += st[i];
  }
}
static void plist(char *s, long long *out){ int i = 0; char *p = strtok(s, ","); while (p && i < MAXN){ out[i++] = atoll(p); p = strtok(NULL, ","); } if (i != n){ fprintf(stderr, "list length %d != n\n", i); exit(2);} }
int main(int argc, char **argv){
  if (argc < 3){ fprintf(stderr, "usage\n"); return 2; }
  n = atoi(argv[1]); k = atoi(argv[2]);
  for (int i = 0; i < n; i++){ b[i] = 1; a[i] = i; }
  int haveB = 0, haveA = 0; long long tmp[MAXN];
  for (int i = 3; i < argc; i++){
    if (!strcmp(argv[i], "-b")){ plist(argv[++i], b); }
    else if (!strcmp(argv[i], "-a")){ plist(argv[++i], tmp); for (int j = 0; j < n; j++) a[j] = (int)tmp[j]; }
    else if (!strcmp(argv[i], "-B")){ plist(argv[++i], B); haveB = 1; }
    else if (!strcmp(argv[i], "-A")){ plist(argv[++i], tmp); for (int j = 0; j < n; j++) A[j] = (int)tmp[j]; haveA = 1; }
    else if (!strcmp(argv[i], "-V")){ char *p = strtok(argv[++i], ","); while (p && nV < 64){ V[nV++] = atoll(p); p = strtok(NULL, ","); } }
    else if (!strcmp(argv[i], "-p")){ part = strtoull(argv[i+1], 0, 10); nparts = strtoull(argv[i+2], 0, 10); i += 2; }
    else { fprintf(stderr, "bad arg %s\n", argv[i]); return 2; }
  }
  if (!haveB) memcpy(B, b, sizeof b);
  if (!haveA) memcpy(A, a, sizeof a);
  if (k < 1 || k > 62){ fprintf(stderr, "k out of range\n"); return 2; }
  pow3[0] = 1; for (int i = 1; i <= 80; i++) pow3[i] = pow3[i-1] * 3;
  int minA = 1000, maxA = -1, mina = 1000, maxa = -1; int idx[64]; for (int i = 0; i < 64; i++) idx[i] = -1;
  uint64_t maskA = 0;
  for (int i = 0; i < n; i++){ if (a[i] < 0 || a[i] >= 40 || A[i] < 0 || A[i] >= 40){ fprintf(stderr, "exponent range\n"); return 2; }
    if (A[i] < minA) minA = A[i]; if (A[i] > maxA) maxA = A[i]; if (a[i] < mina) mina = a[i]; if (a[i] > maxa) maxa = a[i]; }
  for (int i = 0; i < n; i++){ if (idx[A[i]-minA] >= 0){ fprintf(stderr, "A not distinct\n"); return 2; } idx[A[i]-minA] = i; maskA |= (uint64_t)1 << (A[i]-minA); }
  if (nparts < 1 || part >= nparts){ fprintf(stderr, "bad part\n"); return 2; }
  /* overflow bound: |x| <= (|b|max + 3^maxa 2^k) and each step multiplies by at most 3/2 plus 1 */
  { long double bound = 0; for (int i = 0; i < n; i++){ long double v = (long double)(b[i] < 0 ? -b[i] : b[i]); if (v > bound) bound = v; }
    bound += (long double)pow3[maxa] * (long double)((uint64_t)1 << k); bound += 2;
    for (int t = 0; t < k; t++) bound *= 1.5L;
    if (bound > 1e37L){ fprintf(stderr, "overflow risk\n"); return 2; } }
  mk(16, &ty16, &tu16); J = k % 16; mk(J, &tyj, &tuj);
  /* levels: the k steps are cut into chunks, the short one (k mod 16) first; level t fixes the next c[t] bits of r */
  nlev = 0; if (J) lc[nlev++] = J; for (int c = 0; c < k / 16; c++) lc[nlev++] = 16;
  span = maxA - minA; gmaskA = maskA; gminA = minA; gidx = idx;
  i128 base[MAXN], mult[MAXN]; int e0[MAXN];
  for (int i = 0; i < n; i++){ base[i] = b[i]; mult[i] = pow3[a[i]]; e0[i] = a[i]; }
  level(0, base, mult, e0, 0, 0);
  printf("D %d %llu %llu %llu %llu %llu\n", k, (unsigned long long)part, (unsigned long long)nparts, (unsigned long long)tried, (unsigned long long)hits, (unsigned long long)pass);
  return 0;
}
