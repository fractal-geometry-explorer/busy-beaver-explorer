#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// One cycle of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---, cell by cell.
// Reads lines "P K" (P ends in 111).  Runs from P 0^K 1 E>0 to the next cycle start P' 0^K' 1 E>0 and prints
// "K' steps width P'", or HALT, or NONE when no cycle start comes within 4*10^9 steps or 3 million cells.
// usage: cyclemap < pairs
#define N (1 << 22)
static unsigned char t[N];
static char ln[1 << 20];
int main(int c, char** v) {
  const char* T = "1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
  while (scanf("%1048000s", ln) == 1) {
    long K;
    if (scanf("%ld", &K) != 1) break;
    int L = strlen(ln);
    memset(t, 0, N);
    long O = N / 4, p = O, lo, hi;
    for (int i = 0; i < L; i++) t[O + i] = ln[i] - 48;
    p = O + L + K;
    t[p++] = 1;
    lo = O;
    hi = p;
    int q = 4;
    long s = 0;
    int ok = 0;
    for (; s < 4000000000L; s++) {
      if (q == 4 && !t[p] && p == hi && t[p - 1] && s > 0) {
        long z = 0, r = p - 2;
        while (!t[r] && r > lo) {
          r--;
          z++;
        }
        if (z >= 12 && z > K / 2 + 4 && t[r] && t[r - 1] && t[r - 2]) {
          printf("%ld %ld %ld ", z, s, hi - O);
          for (long i = lo; i <= r; i++) putchar(48 + t[i]);
          puts("");
          ok = 1;
          break;
        }
      }
      const char* a = T + 6 * q + 3 * t[p];
      if (a[0] == '-') {
        printf("HALT 0 0 0\n");
        ok = 1;
        break;
      }
      t[p] = a[0] - '0';
      p += a[1] == 'R' ? 1 : -1;
      q = a[2] - 'A';
      if (p < lo) lo = p;
      if (p > hi) hi = p;
      if (p < 9 || p > N - 9) break;
    }
    if (!ok) puts("NONE 0 0 0");
  }
}
