// The whole tape at the second of the two arrivals of the head on new right cells that end a trip, after step FROM, as: step, state, head
// position from the left end, tape from the left end to the head.
//     gcc -O2 -o end_dump end_dump.c && ./end_dump MACHINE FROM | python3 ../py/stream_back.py
#include <stdio.h>
#include <stdlib.h>
#define SIZE (1L << 24)
static unsigned char t[SIZE];
int main(int argc, char **argv) {
  char table[37];
  int k = 0, s = 0;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  long p = SIZE / 4, hi = p, lo = p, from = atof(argv[2]), last = -1000;
  for (long n = 0;; n++) {
    const char *e = table + s * 6 + t[p] * 3;
    if (*e == '-') return printf("halt at step %ld\n", n), 1;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p < lo) lo = p;
    if (p > hi) {
      hi = p;
      if (n >= from && n - last < 100) {
        printf("%ld %c %ld ", n, 'A' + s, p - lo);
        for (long j = lo; j < p; j++) putchar('0' + t[j]);
        putchar('\n');
        return 0;
      }
      last = n;
    }
  }
}
