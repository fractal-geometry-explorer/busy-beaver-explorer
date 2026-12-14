/* e0reads.c: every read of E0 in the run from blank tape, with the cells around it and whether the cell was ever
 * visited before.  The three machines 1RB0RD_1LC0RA_1LA0LB_1RE0LC_{1LC,1LD,1RA}1RF_0RB--- differ only in E0.
 *   gcc -O2 -o e0reads e0reads.c && ./e0reads MACHINE STEPS
 * Prints one line per E0 read (step, offset from the left end, visited width, fresh or OLD, cells -12..+12),
 * then the count of reads of each transition. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  char *m = argv[1]; long long N = atoll(argv[2]);
  int w[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    char *t = m + s * 7 + r * 3;
    if (t[0] == '-') { nx[s][r] = -1; continue; }
    w[s][r] = t[0] - '0'; mv[s][r] = t[1] == 'R' ? 1 : -1; nx[s][r] = t[2] - 'A';
  }
  long L = 1L << 24; unsigned char *tp = calloc(L, 1), *seen = calloc(L, 1);
  long p = L / 2, lo = p, hi = p; int s = 0; long long cnt[6][2] = {{0}}, old = 0;
  for (long long i = 0; i < N; i++) {
    int r = tp[p]; cnt[s][r]++;
    if (s == 4 && r == 0) {
      if (seen[p]) old++;
      printf("E0 step %lld at %ld width %ld %s ", i, p - lo, hi - lo + 1, seen[p] ? "OLD" : "fresh");
      for (long k = p - 12; k <= p + 12; k++) { if (k == p) putchar('['); putchar('0' + tp[k]); if (k == p) putchar(']'); }
      putchar('\n');
    }
    if (nx[s][r] < 0) { printf("HALT at step %lld\n", i); break; }
    seen[p] = 1; tp[p] = w[s][r]; p += mv[s][r]; s = nx[s][r];
    if (p < lo) lo = p; if (p > hi) hi = p;
    if (p < 16 || p >= L - 16) { printf("tape buffer exceeded at step %lld\n", i); break; }
  }
  for (int q = 0; q < 6; q++) printf("%c0 %lld  %c1 %lld\n", 'A' + q, cnt[q][0], 'A' + q, cnt[q][1]);
  printf("E0 reads on a visited cell: %lld\n", old);
  return 0;
}
