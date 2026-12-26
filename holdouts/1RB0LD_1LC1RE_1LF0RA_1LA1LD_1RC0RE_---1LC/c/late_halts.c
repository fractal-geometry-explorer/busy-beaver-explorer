// How late does this machine halt from random starts?  usage: ./late_halts WIDTH STARTS STEPS SEED
// Each start: WIDTH random cells on blank tape, random head cell among them, state A.  Prints, for each power of
// two, the number of starts that halt in steps [2^i, 2^(i+1)), and the number still running after STEPS steps.
// Second line: for each n, how many starts saw C read a 0 on fresh blank tape past the right end (an overflow of
// the right-hand side) at least n times, and how many of them halted before the next such overflow.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 14)
static const char *TM = "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC";
int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: late_halts WIDTH STARTS STEPS SEED\n"); return 1; }
  int width = atoi(argv[1]); long starts = atol(argv[2]), max = atol(argv[3]); srand48(atol(argv[4]));
  int wr[12], mv[12], nx[12]; static unsigned char tape[N];
  for (int i = 0; i < 12; i++) {
    const char *q = TM + i / 2 * 7 + i % 2 * 3;
    wr[i] = *q == '-' ? -1 : *q - '0'; mv[i] = q[1] == 'R' ? 1 : -1; nx[i] = q[2] - 'A';
  }
  long halts[64] = {0}, running = 0, reached[256] = {0}, halted[256] = {0};
  for (long i = 0; i < starts; i++) {
    memset(tape, 0, N);
    for (int j = 0; j < width; j++) tape[N / 2 + j] = lrand48() >> 5 & 1;
    int p = N / 2 + lrand48() % width, s = 0, end = N / 2 + width, over = 0; long t;
    reached[0]++;
    for (t = 0; t < max; t++) {
      int k = 2 * s + tape[p];
      if (wr[k] < 0) break;
      if (p >= end) {
        end = p + 1;
        if (k == 4 && over < 255) reached[++over]++;
      }
      tape[p] = wr[k]; p += mv[k]; s = nx[k];
      if (p <= 0 || p >= N - 1) { fprintf(stderr, "tape too short\n"); return 1; }
    }
    if (t < max) halts[63 - __builtin_clzl(t | 1)]++, halted[over]++; else running++;
  }
  printf("width %d, %ld starts, %ld steps, seed %s: %ld still running; halts by power of two:", width, starts, max, argv[4], running);
  for (int i = 0; i < 64; i++) if (halts[i]) printf(" %d:%ld", i, halts[i]);
  printf("\nhalted/reached by number of overflows:");
  for (int i = 0; i < 256 && reached[i]; i++) printf(" %d:%ld/%ld", i, halted[i], reached[i]);
  puts("");
}
