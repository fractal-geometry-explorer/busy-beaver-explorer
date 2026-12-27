// The stream as a trip right finds it.  After step FROM, once the head has gone left of (right end - DEPTH - 50), wait for
// it to come back to (right end - DEPTH) and print: step, state, the 6 cells behind the head, and the cells from the head to
// the right end (none of them read yet on this trip).
// With a fourth argument BEHIND it prints that many cells behind the head, and the rightmost cell as well.
//     gcc -O2 -o stream_dump stream_dump.c && ./stream_dump MACHINE FROM DEPTH | python3 ../py/stream.py
#include <stdio.h>
#include <stdlib.h>
#define SIZE (1L << 24)
static unsigned char t[SIZE];
int main(int argc, char **argv) {
  char table[37];
  int k = 0, s = 0, phase = 0;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  long p = SIZE / 4, hi = p, from = atof(argv[2]), depth = atol(argv[3]);
  long behind = argc > 4 ? atol(argv[4]) : 6, last = argc > 4 ? 1 : 0;
  for (long n = 0;; n++) {
    if (n >= from && phase == 0 && p < hi - depth - 50) phase = 1;
    if (phase == 1 && p == hi - depth) {
      printf("%ld %c ", n, 'A' + s);
      for (long j = p - behind; j < p; j++) putchar('0' + t[j]);
      putchar(' ');
      for (long j = p; j < hi + last; j++) putchar('0' + t[j]);
      putchar('\n');
      return 0;
    }
    const char *e = table + s * 6 + t[p] * 3;
    if (*e == '-') return printf("halt at step %ld\n", n), 1;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p > hi) hi = p;
  }
}
