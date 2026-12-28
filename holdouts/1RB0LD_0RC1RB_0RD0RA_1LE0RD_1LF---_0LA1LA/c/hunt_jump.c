/* Halt hunt for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA (BMO problem 8), about eight rounds of the round map per step.
 * Same map, checkpoint format ("n x c", near.txt "round x c d") and usage as hunt_fast.c, so it can take over its runs.
 *
Many rounds at once for the round map of BMO problem 8 in S = x + c and d = c - 2x + 2 (-2S <= d <= S + 2):
 *   down (d < 0):  d' = floor((3d + 17)/2) + S,  S' = S + 3 (d even) or S + 5 (d odd)
 *   up   (d >= 2): d' = 3d - 2S - 8,             S' = S + 5
 * u = (d + 2S)/(3S) in [0, 1] follows u -> 3u/2 (u < 2/3), 3u - 2 (u > 2/3) up to a relative error of a few 1/S.
 * [0, 1] is cut into 2^BITS cells.  All u of a cell, and those up to DELTA beside it, make the same w branches (w = its word); a word with m downs maps
 *   d = 2^m q + z - rho S,  0 <= z < 2^m,   to   3^k q + beta S + C[z],   and S to S + s[z]
 * (the parities met on the way depend on z alone).  So one table lookup does the rounding of the whole word.
 * A cell that holds the branch point 2/3 has no word: the caller makes single rounds there, and only there can a halt (d = 0 or 1) be.
  *
 * usage: hunt_jump TARGET_ROUNDS          (longrun checkpoint contract; $LR_CKPT; every checkpoint repeats 2e7 rounds one by one)
 *        hunt_jump --bench ROUNDS X C     (run from (X,C), print final n x c, no files)
 *        hunt_jump --test ROUNDS X C      (the same, and compare with single rounds every 1e5 rounds or so)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef long long i64; typedef unsigned long long u64; typedef unsigned __int128 u128;
static char dir[4096]; static i64 n=0,x=4,c=11; static char nearbuf[1<<20]; static size_t nearlen=0;
static void wfile(const char*name,const char*data,size_t len){
  char p[4200],t[4300]; snprintf(p,sizeof p,"%s/%s",dir,name); snprintf(t,sizeof t,"%s.tmp",p);
  FILE*f=fopen(t,"w"); if(!f){perror(t);exit(2);} fwrite(data,1,len,f); fflush(f); fsync(fileno(f)); fclose(f); rename(t,p);
}
static void ckpt(void){
  char s[256]; int l=snprintf(s,sizeof s,"%lld %lld %lld\n",n,x,c); wfile("near.txt",nearbuf,nearlen); wfile("state",s,l);
  int nn=0; for(size_t i=0;i<nearlen;i++) if(nearbuf[i]=='\n') nn++;
  l=snprintf(s,sizeof s,"round %.6g x=%lld c=%lld S=%lld nearlog=%d\n",(double)n,x,c,x+c,nn-1); wfile("PROGRESS",s,l);
}
#ifndef BITS
#define BITS 9
#endif
#ifndef KMAX
#define KMAX 12
#endif
#define NC (1 << BITS)
#ifndef MMAX
#define MMAX 10                                                     /* most downs in a word: rho S must stay below 2^63 */
#endif
#ifndef GROUPS
#define GROUPS 32
#endif
#define DELTA 0x1p-12L
typedef struct { u64 off; uint32_t a, m; } Hi;                       /* u -> a u / 2^m - off, scale 2^63 */
typedef struct { i64 beta; int32_t rho; uint32_t base, mask, a; uint8_t m, k; } Lo;
static Hi hi[NC + 2]; static Lo lo[NC + 2]; static int32_t *tab; static size_t ntab;
static inline void forced(int up, i64 *d, i64 *S) {
  if (up) { *d = 3 * *d - 2 * *S - 8; *S += 5; }
  else { i64 o = *d & 1; *d = ((3 * *d + 17) >> 1) + *S; *S += 3 + 2 * o; }
}
static void die(const char *s) { fprintf(stderr, "table: %s\n", s); exit(3); }
/* The cell is read from a u that is at most three words old.  Its error at first is at most (drift of S since R was made + 40)/S (the constants of the
 * map and the rounding of U are inside the 40), and each word multiplies it by at most `slope`. */
static long double slope = 0;
static void margin(i64 S) {
  if ((GROUPS * 2 * 5 * KMAX + 40) * slope * slope * slope / S * 1.01L >= DELTA) die("S is too small for GROUPS and BITS");
  if ((long double)S * ((1 << (MMAX - 1)) + 2) >= 0x1p63L) die("S is too large for MMAX");
}
static void build(void) {
  size_t cap = 1 << 16; tab = malloc(cap * 4);
  static char words[NC + 1][KMAX + 1]; static uint32_t bases[NC + 1]; int nw = 0;
  for (int c = 0; c < NC; c++) {
    long double l = (long double)c / NC - DELTA, h = (long double)(c + 1) / NC + DELTA; char w[KMAX + 1]; int k = 0, m = 0;
    while (k < KMAX) {
      if (h < 2.0L / 3 - DELTA) { if (m == MMAX) break; l *= 1.5L; h *= 1.5L; w[k++] = 'd'; m++; }
      else if (l > 2.0L / 3 + DELTA) { l = 3 * l - 2; h = 3 * h - 2; w[k++] = 'u'; }
      else break;
    }
    w[k] = 0; lo[c].k = k; if (!k) continue;
    /* d_k = (a d + b S + ...)/2^m;  off in units of 2^63 */
    i64 a = 1, b = 0; int e = 0; u128 num = 0;                       /* u_k = (a u - num)/2^e */
    for (int i = 0; i < k; i++) {
      if (w[i] == 'd') { a *= 3; num *= 3; b = 3 * b + ((i64)2 << e); e++; }
      else { a *= 3; num = 3 * num + ((u128)2 << e); b = 3 * b - ((i64)2 << e); }
    }
    i64 mask = ((i64)1 << m) - 1, inv = 1; for (int i = 0; i < 6; i++) inv *= 2 - a * inv;
    i64 rho = (b * inv) & mask; if (rho > mask / 2) rho -= mask + 1;
    if ((b - a * rho) & mask) die("rho");
    long double s = (long double)a / (1 << m); if (s > slope) slope = s;
    hi[c].a = a; hi[c].m = m; hi[c].off = (u64)((num << 63) >> m);
    lo[c].rho = rho; lo[c].beta = (b - a * rho) >> m; lo[c].mask = mask; lo[c].a = a; lo[c].m = m;
    int j = 0; while (j < nw && __builtin_strcmp(words[j], w)) j++;
    if (j == nw) {
      __builtin_strcpy(words[nw], w); bases[nw++] = ntab; if (ntab + mask + 1 > cap) tab = realloc(tab, 4 * (cap = 2 * cap + mask));
      for (i64 z = 0; z <= mask; z++) {
        i64 d = z, S = 0; for (int i = 0; i < k; i++) forced(w[i] == 'u', &d, &S);
        if (S > 255 || d >= (1 << 23) || d < -(1 << 23)) die("entry");
        tab[ntab++] = (int32_t)(d * 256 + S);
        for (int t = 0; t < 40; t++) {                               /* the claim about z, on random q and S */
          i64 q = (random() >> 8) - (1 << 22), S0 = random() >> 8, d0 = (q << m) + z - rho * S0, D = d0, T = S0;
          for (int i = 0; i < k; i++) forced(w[i] == 'u', &D, &T);
          if (D != a * q + lo[c].beta * S0 + d || T != S0 + S) die("law");
        }
      }
    }
    lo[c].base = bases[j];
  }
}
/* w rounds at once until at least cnt are done, or the state is in a cell without a word.  S must pass `margin`.
 * U is u 2^63 for the present state, worked out from the exact state two words earlier, so that the cells are known ahead of the exact numbers. */
#define UEX(d, S) ((u64)(((u128)((u64)((d) + 2 * (S)) << sh) * R) >> 64))
#define MAP(U, c) (((U) >> hi[c].m) * hi[c].a - hi[c].off)
#define LOW(c) { const Lo *L = lo + (c); i64 y = d + L->rho * S; int32_t t = tab[L->base + (y & L->mask)]; \
    d = (y >> L->m) * L->a + L->beta * S + (t >> 8); S += t & 255; n += L->k; }
static inline i64 jump(i64 *pS, i64 *pd, i64 cnt) {
  i64 S = *pS, d = *pd, n = 0;
  while (n < cnt) {
    const int sh = __builtin_clzll(3 * S); if (sh != __builtin_clzll(3 * (S + GROUPS * 2 * 5 * KMAX))) break;   /* 3 S passes a power of 2 */
    u64 R = (u64)(((u128)1 << (127 - sh)) / (u128)(3 * S)), U = UEX(d, S);
    for (int g = 0; g < GROUPS; g++) {
      u64 c1 = U >> (63 - BITS); if (__builtin_expect(!hi[c1].a, 0)) goto out;
      u64 V = UEX(d, S), U2 = MAP(U, c1), c2 = U2 >> (63 - BITS);
      V = MAP(V, c1); LOW(c1)
      if (__builtin_expect(!hi[c2].a, 0)) goto out;
      V = MAP(V, c2); LOW(c2)
      U = V;
    }
  }
out:
  *pS = S; *pd = d; return n;
}
/* From round n to at least round stop, or to a halt (returned as 1, with the halting state).  jump leaves the state alone unless it can do whole words;
 * the single rounds are those in the cell of the branch point, and the last few before a small stop. */
static int go(i64 *pn, i64 *pS, i64 *pd, i64 stop, int fast, int log) {
  i64 n = *pn, S = *pS, d = *pd; const i64 most = 2 * GROUPS * KMAX; int r = 0;
  while (n < stop) {
    if (fast && stop - n > most) { n += jump(&S, &d, stop - n - most); if (n >= stop) break; }
    if ((u64)(d + 2) < 6) {
      i64 X = (S - d + 2) / 3;
      if (log && nearlen < sizeof nearbuf - 200) nearlen += snprintf(nearbuf + nearlen, sizeof nearbuf - nearlen, "%lld %lld %lld %lld\n", n, X, S - X, d);
      if (d == 0 || d == 1) { r = 1; break; }
    }
    forced(d > 0, &d, &S); n++;
  }
  *pn = n; *pS = S; *pd = d; return r;
}
int main(int argc, char **argv) {
  int bench = argc >= 5 && argv[1][0] == '-', test = bench && !strcmp(argv[1], "--test"); i64 target = (i64)atof(argv[bench ? 2 : 1]);
  if (bench) { x = atoll(argv[3]); c = atoll(argv[4]); }
  else {
    const char *e = getenv("LR_CKPT"); strcpy(dir, e ? e : "."); char p[4200]; snprintf(p, sizeof p, "%s/state", dir);
    FILE *f = fopen(p, "r"); if (!f) { fprintf(stderr, "no state: start with hunt_fast\n"); return 2; }
    if (fscanf(f, "%lld %lld %lld", &n, &x, &c) != 3) { fprintf(stderr, "bad state\n"); return 2; } fclose(f);
    snprintf(p, sizeof p, "%s/near.txt", dir); f = fopen(p, "r"); if (f) { nearlen = fread(nearbuf, 1, sizeof nearbuf - 1, f); fclose(f); }
  }
  i64 S = x + c, d = c - 2 * x + 2, n0 = n; time_t last = time(0); struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
  build(); margin(S + (i64)2e9); fprintf(stderr, "start n=%lld x=%lld c=%lld\n", n, x, c);
  for (;;) {
    i64 stop = n + (test ? 100000 + random() % 1000 : 200000000); if (stop > target) stop = target;
    int due = !bench && (time(0) - last >= 240 || stop == target);
    if (due || test) {                                               /* a piece both ways */
      i64 e = n + 20000000 < stop ? n + 20000000 : stop, n1 = n, S1 = S, d1 = d, n2 = n, S2 = S, d2 = d;
      int a = go(&n1, &S1, &d1, e, 1, 0), b = go(&n2, &S2, &d2, e, 0, 0);
      if (a != b || n1 != n2 || S1 != S2 || d1 != d2) { fprintf(stderr, "MISMATCH after round %lld\n", n); return 2; }
    }
    int halt = go(&n, &S, &d, stop, 1, !bench);
    x = (S - d + 2) / 3; c = S - x;
    if ((S - d + 2) % 3 || x < 0 || c < 0 || S > (i64)1e17) { fprintf(stderr, "invariant/overflow guard n=%lld S=%lld d=%lld\n", n, S, d); return 2; }
    margin(S + (i64)2e9);
    if (halt) {
      char p[256]; n++; snprintf(p, sizeof p, "HALT at round %lld x=%lld c=%lld\n", n, x, c);
      if (!bench) { ckpt(); wfile("HALT", p, strlen(p)); ckpt(); }
      printf("%s", p); return 0;
    }
    if (due) { ckpt(); last = time(0); }
    if (n >= target) {
      clock_gettime(CLOCK_MONOTONIC, &t1); double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
      printf("%lld %lld %lld\n", n, x, c); fprintf(stderr, "%.3g rounds/s\n", (n - n0) / dt); return 0;
    }
  }
}
