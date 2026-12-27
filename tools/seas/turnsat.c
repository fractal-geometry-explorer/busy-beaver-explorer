// turnsat MACHINE MAXSTEPS T1 T2 ... : for each threshold Tk (increasing), print the tape at step Tk (side S) and at
// the first right turn and the first left turn after it (sides R, L; missing if none comes before the next threshold). A turn is the step at which the head extends the tape on one side after
// last extending it on the other (as in turns.c). Line: side step state head-offset left-end tape.
#include <stdio.h>
#include <stdlib.h>
#define N (1L << 28)
static unsigned char *tape;
int main(int argc, char **argv) {
  char *m = argv[1];
  long long maxs = atoll(argv[2]);
  int nt = argc - 3, k = 0, gotR = 1, gotL = 1;
  int wr[6][2], mv[6][2], nx[6][2];
  tape = calloc(N, 1);
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      char *c = m + s * 7 + r * 3;
      if (c[0] == '-') { nx[s][r] = -1; wr[s][r] = 1; mv[s][r] = 1; }
      else { wr[s][r] = c[0] - '0'; mv[s][r] = c[1] == 'R' ? 1 : -1; nx[s][r] = c[2] - 'A'; }
    }
  long pos = N / 2, lo = pos, hi = pos;
  int st = 0, last = 0;
  long long step = 0, next = nt ? atoll(argv[3]) : maxs + 1;
  while (step < maxs) {
    int r = tape[pos], n = nx[st][r];
    if (n < 0) { printf("HALT %lld\n", step); return 0; }
    tape[pos] = wr[st][r]; pos += mv[st][r]; st = n; step++;
    if (step == next) {
      gotR = gotL = 0; k++; next = k < nt ? atoll(argv[3 + k]) : maxs + 1;
      printf("S %lld %c %ld %ld ", step, 'A' + st, pos - lo, lo - N / 2);
      for (long i = lo; i <= hi; i++) putchar('0' + tape[i]);
      putchar('\n');
    }
    int ev = 0;
    if (pos < lo) { lo = pos; if (lo < 2) { printf("OUT %lld\n", step); return 0; } if (last != -1) { last = -1; ev = -1; } }
    if (pos > hi) { hi = pos; if (hi > N - 2) { printf("OUT %lld\n", step); return 0; } if (last != 1) { last = 1; ev = 1; } }
    if ((ev == 1 && !gotR) || (ev == -1 && !gotL)) {
      if (ev == 1) gotR = 1; else gotL = 1;
      printf("%c %lld %c %ld %ld ", ev > 0 ? 'R' : 'L', step, 'A' + st, pos - lo, lo - N / 2);
      for (long i = lo; i <= hi; i++) putchar('0' + tape[i]);
      putchar('\n');
      if (k == nt && gotR && gotL) return 0;
    }
  }
  return 0;
}
