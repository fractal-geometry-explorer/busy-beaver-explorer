// Prints every sample point (state D reading 1 with no 1 to its left) of the run from blank tape, as
// "S <step> <tokens>", where cN is a run of N blocks 1000 and other tokens are the words between runs.
// usage: dump STEPS      (input for py/hybrid.py)
#include <stdio.h>
#include <stdlib.h>
#define N (1 << 26)
static unsigned char t[N];
static const int W[6][2] = {{1, 0}, {1, 0}, {0, 0}, {1, 0}, {0, 1}, {0, 0}};
static const int M[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {-1, 1}, {1, 0}};
static const int S[6][2] = {{1, 2}, {2, 3}, {3, 2}, {4, 0}, {4, 5}, {0, -1}};
static int blk(long i) { return t[i] == 1 && t[i + 1] == 0 && t[i + 2] == 0 && t[i + 3] == 0; }
int main(int argc, char **argv) {
  long long maxs = atoll(argv[1]), st = 0;
  long h = N / 2, e = h, ol = 0; int s = 0;
  while (st < maxs) {
    int r = t[h];
    if (s == 3 && r == 1 && ol == 0) {
      printf("S %lld ", st);
      long j = h;
      while (j <= e) {
        if (blk(j)) { int c = 0; while (blk(j)) { c++; j += 4; } printf("c%d ", c); }
        else { while (j <= e && !blk(j)) putchar('0' + t[j++]); putchar(' '); }
      }
      putchar('\n');
    }
    if (S[s][r] < 0) { printf("halts at step %lld\n", st); return 0; }
    t[h] = W[s][r];
    if (M[s][r] > 0) { if (t[h]) ol++; h++; } else { h--; if (t[h]) ol--; }
    if (h > e) e = h;
    if (h < 8 || h > N - 64) { printf("out of tape\n"); return 1; }
    s = S[s][r]; st++;
  }
  return 0;
}
