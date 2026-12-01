// Runs 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- cell by cell from the test tapes of shok-ing/bb6:
//   head in state E on a 0, then b^3 aa (ab)^(L-1) 0 (01)^m,  a = 010, b = 011
// and prints the number of steps before the halting transition. shok-ing's tapes use m = 106 (L = 30: 3,671,874,324
// steps, as their Rocq-extracted checker says). A larger m inserts copies of 0101 into the tail, which is how
// the partner machine 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- differs from this one.
//   gcc -O2 -o family family.c && ./family 30 106 && ./family 30 108
#include <stdio.h>
#include <stdlib.h>
static const char *T = "1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---";
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: family L m\n"); return 2; }
  int L = atoi(argv[1]), m = atoi(argv[2]);
  long long N = 1 << 24; unsigned char *t = calloc(N, 1); long long p = N / 2, q = p + 1;
  int w[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    const char *c = T + s * 7 + r * 3;
    if (c[0] == '-') { nx[s][r] = -1; continue; }
    w[s][r] = c[0] - '0'; mv[s][r] = c[1] == 'R' ? 1 : -1; nx[s][r] = c[2] - 'A';
  }
  const char *b = "011", *a = "010";
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) t[q++] = b[j] - '0';
  for (int k = 0; k < 2; k++) for (int j = 0; j < 3; j++) t[q++] = a[j] - '0';
  for (int i = 0; i < L - 1; i++) { for (int j = 0; j < 3; j++) t[q++] = a[j] - '0'; for (int j = 0; j < 3; j++) t[q++] = b[j] - '0'; }
  q++; for (int i = 0; i < m; i++) { t[q++] = 0; t[q++] = 1; }
  int s = 4; unsigned long long n = 0;
  for (;;) {
    int r = t[p]; if (nx[s][r] < 0) break;
    t[p] = w[s][r]; p += mv[s][r]; s = nx[s][r]; n++;
    if (p < 1 || p >= N - 1) { printf("tape too short\n"); return 1; }
  }
  printf("L=%d m=%d: halts, %llu steps before the halting transition (state %c)\n", L, m, n, 'A' + s);
  return 0;
}
