/* late MACHINE T FACTOR BASES RUNS
 *
 * Damaged tapes at many different times: how often do they halt late?
 * Runs MACHINE from blank tape and stops at BASES random steps, spread evenly between T and 10 T.  At each of them, RUNS
 * times: takes the tape, flips one to three random cells of the visited part, and runs on from step t to step FACTOR * t.
 * Prints the machine, the number of runs, the number that halt by the step of the halt in half-decades from t
 * (t..3.16 t, 3.16 t..10 t, ...), and the runs that end otherwise (a loop inside one block, or out of tape).
 *
 * Unlike flip.c, which starts all its runs from one tape, every group of RUNS runs here has a tape of its own.
 * Blocks of 16 cells, one table entry per (state, side of entry, block), as in flip.c.
 * Used by holdouts/SHAPE_SCREENS.md, part 4.   gcc -O3 -march=native -o late tools/c/late.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define K 16
#define HALF 3.16227766
typedef struct { uint16_t b; uint8_t s, d; uint32_t n; } entry; /* s: 6 = halt, 7 = never leaves */
static int W[6][2], D[6][2], S[6][2];
static entry *T;
static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static uint16_t *tp;
static long N = 1L << 20, i, lo, hi;
static int s, d;
static unsigned long long st;
/* run to step L: 0, or 6 halt, 7 never leaves a block, 8 out of tape */
static int run(unsigned long long L) {
  while (st < L) {
    entry e = T[((s * 2 + d) << K) | tp[i]];
    st += e.n;
    if (e.s >= 6) return e.s;
    tp[i] = e.b; s = e.s; d = e.d; i += d ? 1 : -1;
    if (i < lo) lo = i;
    if (i > hi) hi = i;
    if (i < 2 || i > N - 3) return 8;
  }
  return 0;
}
static void table(const char *m) {
  for (int q = 0; q < 6; q++) for (int r = 0; r < 2; r++) {
    const char *p = m + q * 7 + r * 3;
    S[q][r] = p[0] == '-' ? -1 : p[2] - 'A'; W[q][r] = p[0] == '1'; D[q][r] = p[1] == 'R';
  }
  T = malloc(sizeof(entry) * 12 << K);
  for (int q0 = 0; q0 < 6; q0++) for (int dr = 0; dr < 2; dr++) for (uint32_t b = 0; b < 1u << K; b++) {
    int p = dr ? 0 : K - 1, q = q0, fl = 0; uint32_t x = b, n = 0;
    while (p >= 0 && p < K) {
      int r = x >> p & 1;
      if (S[q][r] < 0) { fl = 6; n++; break; }
      x = (x & ~(1u << p)) | (W[q][r] << p); p += D[q][r] ? 1 : -1; q = S[q][r];
      if (++n > 1000000) { fl = 7; break; }
    }
    T[((q0 * 2 + dr) << K) | b] = (entry){x, fl ? fl : q, p >= K, n};
  }
}
int main(int c, char **v) {
  if (c < 6) { fprintf(stderr, "late MACHINE T FACTOR BASES RUNS\n"); return 1; }
  const char *m = v[1];
  unsigned long long t0 = atof(v[2]);
  double fac = atof(v[3]);
  int bases = atoi(v[4]), per = atoi(v[5]), h[12] = {0}, other = 0, tot = 0;
  table(m);
  tp = calloc(N, 2); uint16_t *sv = malloc(2 * N);
  rs ^= t0 * 2654435761u; for (int k = 0; k < 9; k++) rnd();
  unsigned long long *at = malloc(sizeof *at * bases);
  for (int k = 0; k < bases; k++) at[k] = t0 + (unsigned long long)(9.0 * t0 * k / bases) + rnd() % (9 * t0 / bases);
  i = lo = hi = N / 2; s = 0; d = 1;
  for (int k = 0; k < bases; k++) {
    int r = run(at[k]);
    if (r) { printf("%s stops (%d) at step %llu\n", m, r, st); return 0; }
    long a = lo, w = hi - lo + 1, si = i; int ss = s, sd = d; unsigned long long sst = st;
    memcpy(sv, tp + a, 2 * w);
    for (int q = 0; q < per; q++) {
      for (int f = 1 + rnd() % 3; f; f--) { long p = rnd() % (w * K); tp[a + p / K] ^= 1u << (p % K); }
      r = run(fac * sst); tot++;
      if (r == 6) { double x = (double)st / sst; int g = 0; while (x >= HALF && g < 11) { x /= HALF; g++; } h[g]++; }
      else if (r) other++;
      memset(tp + lo, 0, 2 * (hi - lo + 1)); memcpy(tp + a, sv, 2 * w);
      i = si; lo = a; hi = a + w - 1; s = ss; d = sd; st = sst;
    }
  }
  printf("%s %d", m, tot);
  for (int g = 0; g < 4; g++) printf(" %d", h[g]);
  printf(" other %d\n", other);
}
