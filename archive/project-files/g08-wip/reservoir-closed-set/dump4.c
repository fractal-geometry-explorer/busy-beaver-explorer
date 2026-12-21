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
  long long max = atoll(v[2]); int mode = c > 4 ? atoi(v[4]) : 0; unsigned char *t = calloc(N, 1); long h = N / 2, lo = h, hi = h; int s = 0;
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
        int o = 0; while (o <= 8 && (memcmp(t + p + o, w5, 5) || memcmp(t + p + o + 5, w5, 5) || memcmp(t + p + o + 10, w5, 5))) o++;
        if (o <= 8) {
          p += o;
          while (!memcmp(t + p, w5, 5)) { p += 5; a++; }
          if (t[p] == 1) {
            p++;
            while (!memcmp(t + p, w3, 3)) { p += 3; cc++; }
            int nosep = memcmp(t + p, sep, 8) != 0;
            if (nosep && mode >= 3) { p -= 3 * cc + 8; }
            if ((!nosep || mode >= 3) && a > 0) {
              if (nosep) cc = -1;
              long e = hi; while (e >= p && !t[e]) e--;
              if (mode == 2 || mode == 5) goto skip;
              long q = p + 8; long ddd = 0; while (!memcmp(t + q, w3, 3)) { q += 3; ddd++; }
              long bs = q, bl = 0, cs = q;
              for (long i = q; i + 6 <= e; i++) { if (t[i] != t[i + 6]) { if (i - cs > bl) { bl = i - cs; bs = cs; } cs = i + 1; } }
              if (e - 5 - cs > bl) { bl = e - 5 - cs; bs = cs; }
              if (bs < q || bl < 30) { bs = e + 1 - 6; bl = 0; }
              printf("%lld %ld %ld %ld ", k, a, cc, ddd); putchar('p'); for (long i = h + 1; i < h + 1 + o; i++) putchar('0' + t[i]); putchar(' '); for (long i = q; i < bs; i++) putchar('0' + t[i]);
              printf(" %ld ", bl + 6); for (long i = bs; i < bs + 6; i++) putchar('0' + t[i]); putchar(' '); putchar('|');
              for (long i = bs + bl + 6; i <= e; i++) putchar('0' + t[i]); putchar('\n');
              if (mode == 1 || mode == 4) return 0;
              skip:;
            }
          }
        }
        // epoch record
        p = h; long mm = 0;
        while (p + 5 <= hi + 1 && !memcmp(t + p, blk, 5)) { p += 5; mm++; }
        long e = hi; while (e >= p && !t[e]) e--;
        if (mm >= 20 && e - p + 1 <= 600) { printf("EPOCH %lld %ld ", k, mm); for (long i = p; i <= e; i++) putchar('0' + t[i]); putchar('\n'); return 0; }
      }
    }
  }
  printf("END %lld\n", max);
}
