/* Is the tape right of the end word regular in the real run?  At each return of the end word (its first 235 cells, 19
 * steps after the arrival, state A) list the runs that do not fit the frames 1^(3j+4) 0^(3r+2) of lean/Cycle.lean.
 *
 *   gcc -O3 -o rightside rightside.c
 *   python3 ../py/endcycle.py word > word.txt
 *   ./rightside word.txt 2e10          (about 100 s)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
  const char *machine = "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC";
  int next[12]; /* write | right << 1 | state << 2, or -1 */
  char word[1000];
  FILE *f = argc == 3 ? fopen(argv[1], "r") : NULL;
  if (!f || fscanf(f, "%999s", word) != 1 || strlen(word) < 235) { fprintf(stderr, "usage: rightside word.txt STEPS\n"); return 2; }
  for (int i = 0; i < 235; i++) word[i] -= '0';
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *q = machine + 7 * s + 3 * b;
      next[2 * s + b] = q[0] == '-' ? -1 : (q[0] - '0') | (q[1] == 'R') << 1 | (q[2] - 'A') << 2;
    }
  const int size = 1 << 22;
  unsigned char *tape = calloc(size, 1);
  long steps = (long)atof(argv[2]), returns = 0, regular = 0;
  int h = size / 2, lo = h, hi = h, s = 0;
  for (long n = 1; n <= steps; n++) {
    int e = next[2 * s + tape[h]];
    if (e < 0) { printf("halt at step %ld\n", n - 1); return 0; }
    tape[h] = e & 1; h += (e & 2) - 1; s = e >> 2;
    if (h < lo) lo = h;
    if (h > hi) hi = h;
    if (lo < 10 || hi > size - 10) { printf("tape too short at step %ld\n", n); return 1; }
    if (s || h - lo != 5 || memcmp(tape + lo, word, 235)) continue;
    returns++;
    int end = hi, bad = 0;
    while (!tape[end]) end--;
    for (int i = lo + 10, j; i <= end; i = j) { /* from the gap behind the first block and the head's own cells */
      for (j = i; j <= end && tape[j] == tape[i]; j++) {}
      int len = j - i;
      if (tape[i] ? len % 3 == 1 && len >= 4 : len % 3 == 2) continue;
      if (!bad++) printf("return %ld, step %ld, %d cells, irregular:", returns, n, end + 1 - lo);
      printf(" %d%s at %d", len, tape[i] ? " ones" : " blanks", i - lo);
    }
    if (bad) puts(""); else regular++;
  }
  printf("%ld steps, %ld returns, %ld of them with only regular frames on the right\n", steps, returns, regular);
}
