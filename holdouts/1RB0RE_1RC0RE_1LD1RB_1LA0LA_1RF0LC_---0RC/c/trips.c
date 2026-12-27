/* How far does the head of 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC come back to the right?
 * A trip is the stretch between two successive new cells on the left; its depth is the largest distance from the left
 * end of the visited tape.  Counts trips by depth after step 5e7 (the head last touched a new cell on the right at step
 * 26,891,824), in three parts of the run, and prints the distance from the left end to the right end.
 *
 * usage: gcc -O2 -o trips trips.c && ./trips STEPS          (25e9 steps: about 3 minutes, tape 1.5 GB of zero pages)
 */
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 0}, {1, 0}, {9, 0}};
static const int D[6][2] = {{1, 1}, {1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {1, 1}};
static const int Q[6][2] = {{1, 4}, {2, 4}, {3, 1}, {0, 0}, {5, 2}, {9, 2}};
#define BINS 400
static long h[3][BINS];

int main(int argc, char **argv) {
  long S = argc > 1 ? atol(argv[1]) : 1000000000, N = 1500000000, o = N - 100000, x = o, mn = o, mx = o, far = o;
  long next = 100000000, last_right = 0, deepest = 0, n;
  int s = 0;
  unsigned char *t = calloc(N, 1);
  if (!t) return 1;
  for (n = 0; n < S && x > 100; n++) {
    if (x > mx) { mx = x; last_right = n; }
    if (x > far) far = x;
    if (x < mn) {
      long d = far - mn, b = d / 100;
      if (n > 50000000) {
        h[n < S / 4 ? 0 : n < S / 2 ? 1 : 2][b < BINS ? b : BINS - 1]++;
        if (d > deepest) deepest = d;
      }
      mn = far = x;
    }
    if (n == next) {
      printf("step %ld: left end %ld, last new cell on the right at step %ld, deepest trip %ld, right end %ld away\n", n,
             mn - o, last_right, deepest, mx - mn);
      fflush(stdout);
      next *= 2;
    }
    int a = t[x];
    if (s == 5 && !a) { printf("HALT at step %ld\n", n); return 0; }
    t[x] = W[s][a];
    int q = Q[s][a];
    x += D[s][a];
    s = q;
  }
  printf("step %ld: left end %ld, last new cell on the right at step %ld, deepest trip %ld, right end %ld away\n", n, mn - o,
         last_right, deepest, mx - mn);
  for (int k = 0; k < 3; k++) {
    printf("part %d, trips by depth/100:", k);
    for (int i = 0; i < BINS; i++)
      if (h[k][i]) printf(" %d:%ld", i, h[k][i]);
    puts("");
  }
}
