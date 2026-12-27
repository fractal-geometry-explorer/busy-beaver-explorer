// The word at the left end after each visit there: every time the head has reached a new left cell or come within 44 cells of the end, and is
// 60 cells away from it again, the first 40 cells of the visited tape are compared with the last time and printed when they changed, with the
// step, the number of the visit and the number of visits since the last change. The word 1011111110110111111101111111011111110111 is the
// moment when the old block has become a block of 11111110 and a new block starts.
//     gcc -O2 -o births births.c && ./births MACHINE STEPS        (3e10 steps: 3 minutes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIZE (1L << 25)
static unsigned char t[SIZE];

int main(int argc, char **argv) {
  char table[37], old[41] = "", word[41] = "";
  int k = 0, near = 0, s = 0;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  long steps = atof(argv[2]), p = SIZE / 2, lo = p, visits = 0, same = 0;
  for (long n = 0; n < steps; n++) {
    const char *e = table + s * 6 + t[p] * 3;
    if (*e == '-') return printf("halt at step %ld\n", n), 0;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p < lo) lo = p;
    if (p < 50 || p > SIZE - 50) return puts("tape too short"), 1;
    if (p < lo + 44) near = 1;
    else if (near && p == lo + 60) {
      long i = lo;
      while (!t[i]) i++;
      for (int j = 0; j < 40; j++) word[j] = '0' + t[i + j];
      near = 0, visits++, same++;
      if (strcmp(word, old)) {
        printf("%ld visit %ld (+%ld) %s\n", n, visits, same, word);
        strcpy(old, word), same = 0;
      }
    }
  }
  printf("%ld visits\n", visits);
}
