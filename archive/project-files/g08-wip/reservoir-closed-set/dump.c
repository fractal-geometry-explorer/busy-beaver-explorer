// dump MACHINE MAXSTEPS TAPE : run from A> TAPE (blank elsewhere). At every new leftmost cell reached in state A whose
// tape reads  [0] 111 (00111)^a 1 (001)^c 11100111 REST  print: step a c REST   (REST without trailing zeros)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1L << 28)
int W[6][2], Mv[6][2], Nx[6][2];
int main(int c, char **v) {
  char *m = v[1];
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
    char *p = m + i * 7 + b * 3;
    if (p[2] == '-') Nx[i][b] = -1; else { W[i][b] = p[0] - '0'; Mv[i][b] = p[1] == 'R' ? 1 : -1; Nx[i][b] = p[2] - 'A'; }
  }
  long long max = atoll(v[2]); unsigned char *t = calloc(N, 1); long h = N / 2, lo = h, hi = h; int s = 0;
  long L = strlen(v[3]); for (long i = 0; i < L; i++) t[h + i] = v[3][i] - '0'; hi = h + L - 1;
  static const unsigned char w5[5] = {0, 0, 1, 1, 1}, w3[3] = {0, 0, 1}, sep[8] = {1, 1, 1, 0, 0, 1, 1, 1}, blk[5] = {0, 1, 1, 1, 1};
  for (long long k = 1; k <= max; k++) {
    int b = t[h]; if (Nx[s][b] < 0) { printf("HALT %lld\n", k); return 0; }
    t[h] = W[s][b]; h += Mv[s][b]; s = Nx[s][b];
    if (h > hi) hi = h;
    if (h < lo) {
      lo = h;
      if (h < 64 || hi > N - 64) { printf("OUT %lld\n", k); return 1; }
      if (s == 0) {
        long p = h + 1, a = 0, cc = 0;
        if (t[p] && t[p + 1] && t[p + 2]) {
          p += 3;
          while (!memcmp(t + p, w5, 5)) { p += 5; a++; }
          if (t[p] == 1) {
            p++;
            while (!memcmp(t + p, w3, 3)) { p += 3; cc++; }
            if (!memcmp(t + p, sep, 8) && a > 0) {
              long e = hi; while (e >= p && !t[e]) e--;
              printf("%lld %ld %ld ", k, a, cc); for (long i = p + 8; i <= e; i++) putchar('0' + t[i]); putchar('\n');
            }
          }
        }
        // epoch record
        p = h; long mm = 0;
        while (p + 5 <= hi + 1 && !memcmp(t + p, blk, 5)) { p += 5; mm++; }
        long e = hi; while (e >= p && !t[e]) e--;
        if (mm >= 20 && e - p + 1 <= 60) { printf("EPOCH %lld %ld ", k, mm); for (long i = p; i <= e; i++) putchar('0' + t[i]); putchar('\n'); return 0; }
      }
    }
  }
  printf("END %lld\n", max);
}
