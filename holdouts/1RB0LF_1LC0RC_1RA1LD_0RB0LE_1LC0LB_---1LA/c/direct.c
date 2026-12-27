/* 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA run directly from a sample: state A on a 1, blank to the right.
   direct CELLS LIMIT   CELLS: the cells left of the head as 0s and 1s, nearest first.
   gcc -O2 -o direct direct.c; used by ../py/leftmodel.py. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N (1L << 28)
static unsigned char t[N];

/* write (-1: halt), move, next state, for a 0 and a 1 read */
static const int W[6][2] = {{1, 0}, {1, 0}, {1, 1}, {0, 0}, {1, 0}, {-1, 1}};
static const int D[6][2] = {{1, -1}, {-1, 1}, {1, -1}, {1, -1}, {-1, -1}, {0, -1}};
static const int S[6][2] = {{1, 5}, {2, 2}, {0, 3}, {1, 4}, {2, 1}, {0, 0}};

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: direct CELLS LIMIT\n"); return 2; }
  long p = N / 2, n = strlen(argv[1]), limit = atol(argv[2]);
  int q = 0;
  t[p] = 1;
  for (long i = 0; i < n; i++) t[p - 1 - i] = argv[1][i] - '0';
  for (long k = 0; k < limit; k++) {
    int r = t[p];
    if (W[q][r] < 0) { printf("halt %ld\n", k); return 0; }
    t[p] = W[q][r]; p += D[q][r]; q = S[q][r];
    if (p < 2 || p > N - 3) { puts("edge"); return 1; }
  }
  printf("running %ld\n", limit);
  return 0;
}
