/* d1check: run a machine from blank tape and count the D1 reads by the cell to the left of the head.
   For the D1 pair (lean/D1Tie.lean): the two runs agree as long as "1 D>1" (D on a 1, a 1 on its left) never occurs.
   usage: gcc -O2 -o d1check d1check.c && ./d1check <TNF> <steps>
   Measured: in 2*10^9 steps neither 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE nor
   1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE meets "1 D>1" (D1 with 0 left: 42,604,782 and 40,864,914 times). */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s TNF steps\n", argv[0]); return 1; }
  const char *t = argv[1]; long N = atol(argv[2]);
  int ns[6][2], nm[6][2], nw[6][2];
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    const char *p = t + s * 7 + r * 3;
    if (p[0] == '-') { ns[s][r] = -1; continue; }
    nw[s][r] = p[0] - '0'; nm[s][r] = p[1] == 'R' ? 1 : -1; ns[s][r] = p[2] - 'A';
  }
  long L = 1L << 24; unsigned char *tape = calloc(L, 1); long h = L / 2; int s = 0;
  long d10 = 0, d11 = 0, first = -1, i;
  for (i = 0; i < N; i++) {
    int r = tape[h];
    if (s == 3 && r == 1) { if (tape[h - 1]) { d11++; if (first < 0) first = i; } else d10++; }
    int n = ns[s][r];
    if (n < 0) { printf("halt at step %ld\n", i); break; }
    tape[h] = nw[s][r]; h += nm[s][r]; s = n;
    if (h < 2 || h > L - 2) { printf("tape too small at step %ld\n", i); return 2; }
  }
  printf("%ld steps: D1 with 0 on the left %ld, with 1 on the left (1 D>1) %ld, first at %ld\n", i, d10, d11, first);
  return 0;
}
