/* runsnap: run a two-symbol machine from blank tape and print the tape as runs at chosen events.
 *
 * usage: runsnap MACHINE STEPS MODE EVERY START        (MODE, EVERY, START as in rlesnap.c)
 * output per event: "step state headoffset | a.b a.b ..." where each a.b is a run of a 1s followed by b 0s, from the
 * leftmost visited cell to the rightmost (a or b can be 0 at the ends); headoffset counts cells from the left end.
 */
#include <stdio.h>
#include <stdlib.h>
#define N (1 << 26)
static unsigned char tp[N];
int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: runsnap MACHINE STEPS MODE EVERY START\n"); return 2; }
  const char *m = argv[1]; long long T = (long long)atof(argv[2]); char mode = argv[3][0];
  long every = atol(argv[4]); double start = atof(argv[5]);
  int W[6][2], D[6][2], NS[6][2];
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      const char *c = m + s * 7 + r * 3;
      if (c[0] == '-') { NS[s][r] = -1; W[s][r] = 0; D[s][r] = 0; }
      else { W[s][r] = c[0] - '0'; D[s][r] = c[1] == 'R' ? 1 : -1; NS[s][r] = c[2] - 'A'; }
    }
  long p = N / 2, lo = p, hi = p, cnt = 0; int s = 0;
  for (long long t = 0; t < T; t++) {
    int r = tp[p], ns = NS[s][r];
    if (ns < 0) { printf("HALT %lld\n", t); return 0; }
    tp[p] = W[s][r]; p += D[s][r]; s = ns;
    int ev = 0;
    if (p < lo) { lo = p; if (mode == 'L' || mode == 'l') ev = 1; }
    else if (p > hi) { hi = p; if (mode == 'R' || mode == 'r') ev = 1; }
    else if (mode == 'l' && p == lo) ev = 1;
    else if (mode == 'r' && p == hi) ev = 1;
    if (ev && t + 1 >= start && cnt++ % every == 0) {
      printf("%lld %c %ld |", t + 1, 'A' + s, p - lo);
      long i = lo;
      while (i <= hi) {
        long a = 0, b = 0;
        while (i <= hi && tp[i] == 1) { a++; i++; }
        while (i <= hi && tp[i] == 0) { b++; i++; }
        printf(" %ld.%ld", a, b);
      }
      putchar('\n');
    }
    if (p < 2 || p > N - 3) { printf("OUT %lld\n", t + 1); return 1; }
  }
  return 0;
}
