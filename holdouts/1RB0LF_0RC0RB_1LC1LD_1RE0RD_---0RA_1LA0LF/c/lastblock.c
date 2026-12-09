// lastblock MACHINE STEPS [EXTRA]: every arrival of the head at the separator of the last block of 1s (the 0 just
// left of the rightmost block), coming from the left: the state and the block length n.  Prints a histogram and a
// DANGER line for each arrival in B or D with n <= 3 (with n <= 2 the twin's extra 1 does not stay attached to the
// last block; py/lastblock.py).  EXTRA=1 starts from the twin's tape (one 1 right of the head).
#include <stdio.h>
#include <stdlib.h>
int W[6][2], Mv[6][2], S[6][2];
int main(int argc, char **argv) {
  char *m = argv[1]; long long N = atoll(argv[2]); int x = argc > 3 ? atoi(argv[3]) : 0;
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) { char *t = m + 7 * i + 3 * b; if (t[2] == '-') { S[i][b] = -1; continue; }
    W[i][b] = t[0] - '0'; Mv[i][b] = t[1] == 'R' ? 1 : -1; S[i][b] = t[2] - 'A'; }
  long SZ = 1L << 26; unsigned char *tp = calloc(SZ, 1); long p = SZ / 2; int s = 0; if (x) tp[p + 1] = 1;
  long h = p + 1; while (!tp[h]) h--; long sep = h; while (tp[sep]) sep--;
  long long cnt[6][64] = {{0}};
  for (long long n = 0; n < N; n++) { int b = tp[p]; if (S[s][b] < 0) { printf("HALT %lld\n", n); break; }
    tp[p] = W[s][b]; long q = p; p += Mv[s][b]; s = S[s][b];
    if (q >= sep - 2) { long hh = h + 3; if (p > hh) hh = p + 1; while (!tp[hh]) hh--; h = hh; long ss = h; while (tp[ss]) ss--; sep = ss; }
    if (p == sep && q == sep - 1) { int len = h - sep; if (len > 63) len = 63; cnt[s][len]++;
      if (len <= 3 && (s == 1 || s == 3)) printf("DANGER step %lld state %c n=%d\n", n, 'A' + s, len); }
  }
  for (int st = 0; st < 6; st++) for (int l = 0; l < 64; l++) if (cnt[st][l]) printf("%c n=%d: %lld\n", 'A' + st, l, cnt[st][l]);
}
