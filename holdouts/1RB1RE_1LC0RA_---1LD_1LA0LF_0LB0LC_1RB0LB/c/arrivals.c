// The arrivals at the right end of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB (27 December 2026).
// At the first new cell on the right after each new cell on the left (after step FROM, tape over 1,000 cells), the end
// of the tape is  ... P 1^a 00 (10)^j 1 S>  with S = B or E.  Prints "S a j" and the last 16 finished pieces (a k),
// nearest the end last.  usage: gcc -O2 -o arrivals arrivals.c && ./arrivals 10000000000 1000000 > arrivals.txt
#include <stdio.h>
#include <stdlib.h>
#define N (1 << 24)
static unsigned char t[N];
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
int main(int argc, char **argv) {
  if (argc < 3) return 1;
  long long max = atoll(argv[1]), from = atoll(argv[2]);
  int p = N / 2, s = 0, lo = p, hi = p, side = 0;
  long long n = 0, bad = 0;
  while (n < max) {
    int r = t[p];
    if (s == 2 && r == 0) { printf("HALT at step %lld\n", n); return 0; }
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; n++;
    if (p > hi) {
      hi = p;
      if (side != 1 && n >= from && hi - lo > 1000) {
        int e = p - 1, j = 0, a = 0, pa[16], pk[16];
        if (t[e] != 1) { bad++; goto next; }
        e--;
        while (t[e] == 0 && t[e - 1] == 1) { j++; e -= 2; }       // (10)^j read backwards
        if (t[e] || t[e - 1]) { bad++; goto next; }
        e -= 2;
        while (t[e] == 1) { a++; e--; }
        for (int q = 15; q >= 0; q--) {                           // pieces 1^a 00 (10)^k, right to left
          int k = 0, b = 0;
          while (t[e] == 0 && t[e - 1] == 1) { k++; e -= 2; }
          if (t[e] || t[e - 1]) { bad++; goto next; }
          e -= 2;
          while (t[e] == 1) { b++; e--; }
          pa[q] = b; pk[q] = k;
        }
        printf("%c %d %d", "ABCDEF"[s], a, j);
        for (int q = 0; q < 16; q++) printf(" %d %d", pa[q], pk[q]);
        printf("\n");
      }
    next:
      side = 1;
    } else if (p < lo) { lo = p; side = -1; }
  }
  fprintf(stderr, "arrivals not of the form: %lld\n", bad);
  return 0;
}
