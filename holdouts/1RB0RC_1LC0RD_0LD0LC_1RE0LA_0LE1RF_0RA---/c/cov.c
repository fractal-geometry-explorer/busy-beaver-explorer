// Checks the hypothesis of lean/Never.lean on the run from blank tape: every sample point (state D reading 1 with
// no 1 to its left) at or after step START is `Cov`, that is the start of one of the sweeps proved in lean/Sweep.lean.
// usage: cov STEPS START     prints the number of sample points checked, the failures, and the tape at START.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 26)
static unsigned char t[N];
static const int W[6][2] = {{1, 0}, {1, 0}, {0, 0}, {1, 0}, {0, 1}, {0, 0}};
static const int M[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {-1, 1}, {1, 0}};
static const int S[6][2] = {{1, 2}, {2, 3}, {3, 2}, {4, 0}, {4, 5}, {0, -1}};
static long e;  // last cell that may be 1
static int at(long i, const char *w) {  // the word w is on the tape at i
  for (int k = 0; w[k]; k++) if (t[i + k] != w[k] - '0') return 0;
  return 1;
}
static int blk(long i) { return at(i, "1000"); }
static int zero_from(long i) { for (long j = i; j <= e; j++) if (t[j]) return 0; return 1; }
// bounce words u of the sweeps `sweep` (chain_*), `sweep_m0`, and the overflows inside the tape
static const char *U[] = {"100110", "100101000", "1001010011", "10010100101000", "11", "101000", "1001000",
                          "10010101000", 0};
static int cov(long h) {
  long i = h; int x1 = 0;
  while (blk(i)) { i += 4; x1++; }
  if (x1 == 0) return at(h, "10011000");                   // s_hat
  int nw = 0, last = x1;                                   // walls crossed, size of the last run of blocks
  for (;;) {
    for (int k = 0; U[k]; k++) if (at(i, U[k])) return 1;
    if (at(i, "1001") && zero_from(i + 4)) return 1;        // sweep_overflow
    if (at(i, "01000") && (nw > 0 ? last >= 1 : x1 >= 2)) return 1;  // sweep_z, sweep_z0
    if (!at(i, "10011")) return 0;
    i += 5; nw++; last = 0;
    while (blk(i)) { i += 4; last++; }
  }
}
int main(int argc, char **argv) {
  long long maxs = atoll(argv[1]), start = atoll(argv[2]), st = 0, n = 0, bad = 0;
  long h = N / 2, ol = 0; int s = 0, shown = 0;
  e = h;
  while (st < maxs) {
    int r = t[h];
    if (s == 3 && r == 1 && ol == 0 && st >= start) {
      n++;
      if (!cov(h)) { bad++; if (bad <= 5) printf("not Cov at step %lld\n", st); }
      if (!shown) {
        shown = 1; printf("start: step %lld, tape ", st);
        for (long j = h; j <= e; j++) putchar('0' + t[j]);
        printf("\n");
      }
    }
    if (S[s][r] < 0) { printf("halts at step %lld\n", st); return 0; }
    int w = W[s][r];
    t[h] = w;
    if (M[s][r] > 0) { if (t[h]) ol++; h++; } else { h--; if (t[h]) ol--; }
    if (h > e) e = h;
    if (h < 8 || h > N - 64) { printf("out of tape\n"); return 1; }
    s = S[s][r]; st++;
  }
  printf("steps %lld, sample points from step %lld: %lld, not Cov: %lld\n", maxs, start, n, bad);
  return 0;
}
