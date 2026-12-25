// 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB from blank tape, cell by cell; at every record 0^inf D> 0 X: prints the
// step and X. usage: records STEPS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c, char** v) {
  const char* M = "1RB1LC1LA0RE0LD---1RE0LF1RF0RD1LD0LB";
  long N = atol(v[1]);
  long Z = 1 << 22;
  char* t = calloc(2 * Z, 1);
  long p = Z, lo = Z, hi = Z, n = 0;
  int q = 0;
  while (n < N) {
    int s = t[p];
    const char* a = M + 6 * q + 3 * s;
    if (a[0] == '-') {
      puts("HALT");
      break;
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    n++;
    if (p > hi) hi = p;
    if (p < lo) {
      lo = p;
      if (q == 3) {
        long h = hi;
        while (!t[h]) h--;
        printf("%ld ", n);
        for (long i = p + 1; i <= h; i++) putchar('0' + t[i]);
        putchar('\n');
      }
    }
  }
}
