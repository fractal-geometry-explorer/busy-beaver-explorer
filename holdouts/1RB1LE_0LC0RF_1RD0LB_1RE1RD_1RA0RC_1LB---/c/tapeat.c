/* The tape at a given return of the head to the left end, by plain simulation (for py/longend.py).

   usage: tapeat MACHINE MIRROR N
   Prints the step and the cells between the outermost visited cells at the N-th left turn on a new outermost cell (counted from 0;
   turns less than 13 steps after the previous one belong to the same visit).  MIRROR=1 exchanges left and right. */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: tapeat MACHINE MIRROR N\n"); return 2; }
  const char *m = argv[1];
  int mir = atoi(argv[2]), wr[12], mv[12], nx[12];
  long target = atol(argv[3]);
  for (int i = 0; i < 12; i++) {
    const char *x = m + 7 * (i / 2) + 3 * (i % 2);
    if (x[2] == '-') { nx[i] = -1; continue; }
    wr[i] = x[0] - '0';
    mv[i] = ((x[1] == 'R') ^ mir) ? 1 : -1;
    nx[i] = x[2] - 'A';
  }
  long size = 1L << 24, p = size / 2, lo = p, hi = p, k = 0, last = -100, turns = 0;
  unsigned char *t = calloc(size, 1);
  int st = 0, prev = -1;
  for (;;) {
    int i = 2 * st + t[p];
    if (nx[i] < 0) { printf("HALT %ld\n", k); return 1; }
    t[p] = wr[i];
    if (mv[i] == 1 && prev == -1 && p <= lo && hi > p + 4 && k - last > 12) {
      last = k;
      if (turns++ == target) {
        printf("%ld ", k);
        for (long q = lo; q <= hi; q++) putchar('0' + t[q]);
        putchar('\n');
        return 0;
      }
    }
    prev = mv[i]; p += mv[i]; st = nx[i]; k++;
    if (p < lo) lo = p;
    if (p > hi) hi = p;
    if (p < 8 || p > size - 8) { fprintf(stderr, "tape too long\n"); return 2; }
  }
}
