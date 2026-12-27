/* flipcheck MACHINE < lines "HALT base_step cell halt_step" of flip.c
 * Repeats each line cell by cell: run from blank tape to base_step, flip the cell, run to the halt, compare the step.
 * gcc -O2 -o flipcheck tools/c/flipcheck.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c, char **v) {
  static unsigned char t[1 << 24];
  unsigned long long a, h; long p; int ok = 0, bad = 0;
  while (c > 1 && scanf(" HALT %llu %ld %llu", &a, &p, &h) == 3) {
    memset(t, 0, sizeof t);
    long i = 1 << 23; int q = 0; unsigned long long n = 0;
    for (;; ) {
      if (n == a) t[(1 << 23) + p] ^= 1;
      const char *e = v[1] + q * 7 + t[i] * 3;
      n++;
      if (e[0] == '-') break;
      t[i] = e[0] == '1'; i += e[1] == 'R' ? 1 : -1; q = e[2] - 'A';
      if (n > h + 10) break;
    }
    if (n == h) ok++; else bad++;
  }
  printf("%d confirmed, %d wrong\n", ok, bad);
  return bad > 0;
}
