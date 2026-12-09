// deepest MACHINE STEPS THR: for each cycle of the left gadget (four left-end records in state F), the rightmost
// cell the head reached in it, printed when it is right of cell THR (the start is cell 0).
#include <stdio.h>
#include <stdlib.h>
int W[6][2], Mv[6][2], S[6][2];
int main(int argc, char **argv) {
  char *m = argv[1]; long long N = atoll(argv[2]); long thr = atol(argv[3]);
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) { char *t = m + 7 * i + 3 * b; if (t[2] == '-') { S[i][b] = -1; continue; }
    W[i][b] = t[0] - '0'; Mv[i][b] = t[1] == 'R' ? 1 : -1; S[i][b] = t[2] - 'A'; }
  long SZ = 1L << 27; unsigned char *tp = calloc(SZ, 1); long p = SZ / 2, lo = p; int s = 0; long mx = p; long long rec = 0;
  for (long long n = 0; n < N; n++) { int b = tp[p]; if (S[s][b] < 0) { printf("HALT %lld\n", n); break; }
    tp[p] = W[s][b]; p += Mv[s][b]; s = S[s][b]; if (p > mx) mx = p;
    if (p < lo) { lo = p; if (s == 5 && ++rec % 4 == 0) { if (mx - SZ / 2 > thr) printf("%lld %ld\n", n, mx - SZ / 2); mx = p; } }
  }
}
