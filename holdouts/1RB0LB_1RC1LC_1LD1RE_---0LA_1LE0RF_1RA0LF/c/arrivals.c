// In which state do trips to the left arrive at the block (10110101)^n 101101 at the left end (lean/LeftEnd.lean, visit_D and visit_A)?
// After every visit to the left end the end of the block is looked up; the next trip to the left that reads the 0 next to the block is
// counted under the state it is then in (blocks of at least 2 words 10110101). Arrivals in A, which replace the block, are printed.
//     gcc -O2 -o arrivals arrivals.c && ./arrivals MACHINE STEPS        (3e9 steps: 20 seconds)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIZE (1L << 25)
static unsigned char t[SIZE];

int main(int argc, char **argv) {
  static const char word[8] = {1, 0, 1, 1, 0, 1, 0, 1};
  char table[37];
  int k = 0, s = 0, right = 1, look = 0;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  long steps = atof(argv[2]), p = SIZE / 2, lo = p, ext = p, end = 0, visits = 0, count[6] = {0};
  for (long n = 0; n < steps; n++) {
    const char *e = table + s * 6 + t[p] * 3;
    if (right) {
      if (p > ext) ext = p;
      else if (p < ext - 9) {
        right = 0, ext = p;
        if (look) {
          long i = lo;
          look = 0;
          while (!t[i]) i++;
          for (end = i; !memcmp(t + end, word, 8);) end += 8;
          if (end - i < 16) end = 0;
        }
      }
    } else if (p < ext) {
      ext = p;
      if (end && p == end - 3) {
        count[s]++;
        if (s == 0) printf("step %ld, visit %ld: arrival in A at a block of %ld words\n", n, visits, (end - lo) / 8);
      }
    } else if (p > ext + 9) {
      if (ext < lo + 12) visits++, look = 1;
      right = 1, ext = p;
    }
    if (*e == '-') return printf("halt at step %ld\n", n), 0;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p < lo) lo = p;
    if (p < 50 || p > SIZE - 50) return puts("tape too short"), 1;
  }
  printf("%ld visits; arrivals:", visits);
  for (int i = 0; i < 6; i++) printf(" %c %ld", 'A' + i, count[i]);
  puts("");
}
