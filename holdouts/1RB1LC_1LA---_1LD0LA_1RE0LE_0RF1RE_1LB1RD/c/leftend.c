/* The left end of the tape of 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD (see ../README.md, "two sweeps").
 *
 * usage: gcc -O2 -o leftend leftend.c && ./leftend STEPS
 *
 * Plain simulation from blank tape.  The region R is the longest prefix (111110)^n of the tape starting at its
 * leftmost 1 (cell l).  Reported:
 *  - arrivals: left sweeps that reach the left end (state C reading 0 with a 0 to its left, rule c_00, at l-1 or
 *    l-2), and whether the halting pattern 0 0 1 C>0 ever occurs (it would be a halt);
 *  - stops: every other turn of a left sweep (rule c_110, state C reading 0 with 1 1 to its left), by its distance
 *    from the end of R; the smallest distance after the first 10^5 steps;
 *  - n, the number of words of R, at the end.
 */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000000L;
  long W = 1L << 25;
  unsigned char *t = calloc(W, 1);
  long p = W / 2, l = W / 2;
  int q = 0, seen1 = 0;
  /* states A..F = 0..5; write, move, next */
  static const int wr[6][2] = {{1, 1}, {1, 0}, {1, 0}, {1, 0}, {0, 1}, {1, 1}};
  static const int mv[6][2] = {{1, -1}, {-1, 0}, {-1, -1}, {1, -1}, {1, 1}, {-1, 1}};
  static const int nx[6][2] = {{1, 2}, {0, -1}, {3, 0}, {4, 4}, {5, 4}, {1, 3}};
  long arrivals = 0, stops = 0, mind = -1, pats = 0, hist[64] = {0};
  for (long n = 0; n < N; n++) {
    int s = t[p];
    if (q == 1 && s == 1) { printf("HALT at step %ld\n", n); return 1; }
    if (q == 2 && s == 0) {
      if (t[p - 1] == 1 && t[p - 2] == 0 && t[p - 3] == 0) pats++;          /* 0 0 1 C>0 */
      else if (t[p - 1] == 0) arrivals++;                                    /* c_00 */
      else if (t[p - 1] == 1 && t[p - 2] == 1 && n > 100000) {               /* c_110 */
        long e = l;
        while (t[e] && t[e + 1] && t[e + 2] && t[e + 3] && t[e + 4] && !t[e + 5]) e += 6;
        long d = p - e;
        int b = 0;
        while (b < 63 && (1L << b) <= (d > 0 ? d : 0)) b++;
        hist[b]++;
        stops++;
        if (mind < 0 || d < mind) mind = d;
      }
    }
    t[p] = wr[q][s];
    if (t[p] && (!seen1 || p < l)) { l = p; seen1 = 1; }
    int m = mv[q][s];
    q = nx[q][s];
    p += m;
    if (p < 8 || p >= W - 8) { printf("tape full at step %ld\n", n); return 2; }
  }
  long e = l;
  while (t[e] && t[e + 1] && t[e + 2] && t[e + 3] && t[e + 4] && !t[e + 5]) e += 6;
  printf("%ld steps, no halt; halting pattern met %ld times\n", N, pats);
  printf("left sweeps that reached the left end: %ld\n", arrivals);
  printf("region (111110)^n at the end: n = %ld\n", (e - l) / 6);
  printf("other left-sweep turns after step 10^5: %ld, nearest to the region end: %ld cells\n", stops, mind);
  printf("by distance d from the region end:");
  for (int b = 0; b < 64; b++) if (hist[b]) printf(" d<2^%d:%ld", b, hist[b]);
  printf("\n");
  return 0;
}
