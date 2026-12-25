// 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE--- from blank tape, cell by cell; at every record X 1 E>0: prints X.
// usage: records STEPS
#include <stdio.h>
#include <stdlib.h>
int main(int c, char** v) {
  const char* M = "1RB0LE1RC0LB1RD1RF1RE0RB1LA0RD0RE---";
  long N = atol(v[1]);
  long Z = 1 << 20;
  char* t = calloc(2 * Z, 1);
  long p = Z, lo = Z, hi = Z;
  int q = 0;
  for (long n = 0; n < N; n++) {
    const char* a = M + 6 * q + 3 * t[p];
    if (a[0] == '-') {
      puts("HALT");
      break;
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    if (p < lo) lo = p;
    if (p > hi) {
      hi = p;
      if (q == 4 && t[p - 1]) {
        long l = lo;
        while (!t[l]) l++;
        for (long i = l; i < p - 1; i++) putchar('0' + t[i]);
        putchar('\n');
      }
    }
  }
}
