/* leftsnaps: direct simulation of TM (any table in the standard text form) from blank tape; prints the tape each time
 * the head extends the tape on the left (a new leftmost cell), as a line "step state leftend cells" (leftend =
 * position of the left end, start cell = 0; cells from the left end to the rightmost visited).
 *   leftsnaps TM STEPS [every]   (print one snapshot in `every`)
 * Build: gcc -O3 -o leftsnaps leftsnaps.c        Trust level: trusted computation (our C).
 */
#include <stdio.h>
#include <stdlib.h>
static const char *TM;
static int W[6][2], D[6][2], NX[6][2];
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: leftsnaps TM STEPS [every]\n"); return 2; }
  TM = argv[1]; argc--; argv++;
  int START = 0;
  long long S = argc > 1 ? atoll(argv[1]) : 100000000;
  long every = argc > 2 ? atol(argv[2]) : 1;
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *t = TM + 7 * s + 3 * b;
    if (t[2] == '-') { NX[s][b] = -1; continue; }
    W[s][b] = t[0] - '0'; D[s][b] = t[1] == 'R' ? 1 : -1; NX[s][b] = t[2] - 'A';
  }
  long SZ = 1L << 26; unsigned char *tape = calloc(SZ, 1); long p = SZ / 2, lo = p, hi = p; int st = START;
  long cnt = 0;
  for (long long i = 0; i < S; i++) {
    int b = tape[p];
    if (NX[st][b] < 0) { printf("HALT %lld\n", i); return 0; }
    tape[p] = W[st][b]; p += D[st][b]; st = NX[st][b];
    if (p > hi) hi = p;
    if (p < lo) {
      lo = p;
      if (cnt++ % every == 0) { printf("%lld %c %ld ", i + 1, 'A' + st, lo - SZ / 2); for (long q = lo; q <= hi; q++) putchar('0' + tape[q]); putchar('\n'); }
    }
  }
  return 0;
}
