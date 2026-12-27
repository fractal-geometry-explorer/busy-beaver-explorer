/* Tick log of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB.
 * A tick is a turn of B at the right end of the tape. For every tick this prints
 *   step  head  start-of-tail  left-end  the 24 cells before the tail and its first two cells
 * where the tail is the alternating stretch that ends at the head.
 * Usage: ticks <steps>        (3e10 steps: 195,775 ticks, about 80 s, 64 MB of tape) */
#include <stdio.h>
#include <stdlib.h>
static unsigned char t[1 << 26];
int main(int c, char **v) {
  long N = c > 1 ? atol(v[1]) : 1000000000L, p = 1 << 24, o = p, mx = p, mn = p;
  int s = 0;
  for (long i = 0; i < N; i++) {
    int r = t[p];
    switch (s * 2 + r) {
      case 0: t[p] = 1; p++; s = 1; break;            /* A0 1RB */
      case 1: t[p] = 1; p--; s = 3; break;            /* A1 1LD */
      case 2: t[p] = 0;                               /* B0 0LC */
        if (p >= mx) {
          long q = p - 1;
          while (q > mn && t[q] != t[q - 1]) q--;
          printf("%ld %ld %ld %ld ", i, p - o, q - o, mn - o);
          for (long x = q - 24; x <= q + 1; x++) putchar('0' + t[x]);
          putchar('\n');
        }
        p--; s = 2; break;
      case 3: t[p] = 0; p++; s = 0; break;            /* B1 0RA */
      case 4: t[p] = 1; p++; s = 0; break;            /* C0 1RA */
      case 5: t[p] = 1; p--; s = 2; break;            /* C1 1LC */
      case 6: t[p] = 1; p++; s = 4; break;            /* D0 1RE */
      case 7: t[p] = 0; p--; s = 2; break;            /* D1 0LC */
      case 8: printf("HALT %ld\n", i); return 0;      /* E0 --- */
      case 9: t[p] = 1; p++; s = 5; break;            /* E1 1RF */
      case 10: t[p] = 0; p++; s = 3; break;           /* F0 0RD */
      case 11: t[p] = 0; p++; s = 1; break;           /* F1 0RB */
    }
    if (p > mx) mx = p;
    if (p < mn) mn = p;
  }
  return 0;
}
