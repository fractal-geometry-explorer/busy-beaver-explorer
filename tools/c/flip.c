/* flip MACHINE T0 T1 FLIPS [LIST]
 *
 * One flipped cell: does the machine halt soon after, late, or not at all?
 * Runs MACHINE from blank tape to step T0, then FLIPS times: takes that tape again, flips one random cell of the visited
 * part, and runs on to step T1.  Prints how many of the runs halt, by the step of the halt in half-decades from T0
 * (T0..3.16 T0, 3.16 T0..10 T0, ...).  With LIST a line "HALT base_step cell halt_step" is printed for each halt
 * (cell 0 is the start cell, steps count as on bbchallenge), which flipcheck.c repeats cell by cell.
 *
 * Blocks of 16 cells, one table entry per (state, side of entry, block); about 2e9 steps a second.
 * Used by holdouts/SHAPE_SCREENS.md, part 3.   gcc -O3 -march=native -o flip tools/c/flip.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define K 16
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
int main(int c, char **v) {
  if (c < 5) { fprintf(stderr, "flip MACHINE T0 T1 FLIPS [LIST]\n"); return 1; }
  const char *m = v[1];
  unsigned long long t0 = atof(v[2]), t1 = atof(v[3]);
  int M = atoi(v[4]), list = c > 5;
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
  tp = calloc(N, 2); uint16_t *sv = malloc(2 * N);
  i = lo = hi = N / 2; s = 0; d = 1;
  int r = run(t0);
  if (r) { printf("%s stops (%d) before the first flip, step %llu\n", m, r, st); return 0; }
  memcpy(sv, tp, 2 * N);
  long si = i, slo = lo, shi = hi; int ss = s, sd = d; unsigned long long sst = st;
  int h[12] = {0}, other = 0;
  for (int k = 0; k < M; k++) {
    memcpy(tp, sv, 2 * N); i = si; lo = slo; hi = shi; s = ss; d = sd; st = sst;
    long p = rnd() % ((shi - slo + 1) * K);
    tp[slo + p / K] ^= 1u << (p % K);
    r = run(t1);
    if (r == 6) {
      double x = (double)st / t0; int g = 0;
      while (x >= 3.16227766 && g < 11) { x /= 3.16227766; g++; }
      h[g]++;
      if (list) printf("HALT %llu %ld %llu\n", sst, (slo - N / 2) * K + p, st);
    } else if (r) other++;
  }
  printf("%s w%ld halts/%d by half-decade:", m, (shi - slo + 1) * K, M);
  for (int g = 0; g < 5; g++) printf(" %d", h[g]);
  printf("  other %d\n", other);
}
