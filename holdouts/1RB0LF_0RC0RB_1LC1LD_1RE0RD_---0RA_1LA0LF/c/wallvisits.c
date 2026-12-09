// wallvisits MACHINE STEPS [EXTRA]: every visit of the head to the wall (within 16 cells of the rightmost 1),
// with the last 151 cells before and after (a visit ends when the head is 200 cells left of the rightmost 1).
// EXTRA=1 starts from the twin's tape.
#include <stdio.h>
#include <stdlib.h>
int W[6][2], Mv[6][2], S[6][2];
int main(int argc, char **argv) {
  char *m = argv[1]; long long N = atoll(argv[2]); int x = argc > 3 ? atoi(argv[3]) : 0;
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) { char *t = m + 7 * i + 3 * b; if (t[2] == '-') { S[i][b] = -1; continue; }
    W[i][b] = t[0] - '0'; Mv[i][b] = t[1] == 'R' ? 1 : -1; S[i][b] = t[2] - 'A'; }
  long SZ = 1L << 27; unsigned char *tp = calloc(SZ, 1); long p = SZ / 2; int s = 0; if (x) tp[p + 1] = 1;
  long h = p + 1; while (!tp[h]) h--; int inv = 0;
  for (long long n = 0; n < N; n++) { int b = tp[p]; if (S[s][b] < 0) { printf("HALT %lld\n", n); break; }
    tp[p] = W[s][b]; p += Mv[s][b]; s = S[s][b];
    if (p > h - 200) {
      if (p > h - 16 && !inv) { inv = 1; printf("visit %lld %c\n before ", n, 'A' + s); for (long i = h - 150; i <= h; i++) putchar('0' + tp[i]); putchar('\n'); }
      if (p >= h) { long hh = p + 3; while (!tp[hh]) hh--; h = hh; }
    } else if (inv) { inv = 0; long hh = h + 3; while (!tp[hh]) hh--; h = hh; printf(" after  ");
      for (long i = h - 150; i <= h; i++) putchar('0' + tp[i]);
      printf("  (n=%lld, rightmost 1 at %ld)\n", n, h - SZ / 2); }
  }
}
