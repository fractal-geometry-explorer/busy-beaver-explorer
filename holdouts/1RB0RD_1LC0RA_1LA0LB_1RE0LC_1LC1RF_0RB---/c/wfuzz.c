/* wfuzz.c: start the machine on 11010 w (10)^k 1, head on the leftmost cell in state C (the left-end arrival of the
 * outer phase, Rules.lean), with w a random word over c = 1101010 and a = 10 (1 to MAXB blocks of 1-3 c's and 0-MAXA
 * a's, k = 2..MAXA+1), and count halts within STEPS steps.  With STRAY = 1, a stray cell "1" is put after the c's of a
 * block with probability 1/2 (the shape the R03 stall halt passes through).
 *   gcc -O2 -o wfuzz wfuzz.c && ./wfuzz MACHINE STEPS TRIALS MAXB MAXA SEED STRAY */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs = 88172645463325252ULL;
static unsigned long long xr(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int main(int argc, char **argv) {
  char *m = argv[1]; long long N = atoll(argv[2]); int trials = atoi(argv[3]), maxb = atoi(argv[4]), maxa = atoi(argv[5]);
  rs += atoi(argv[6]); int stray = atoi(argv[7]);
  int w[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    char *t = m + s * 7 + r * 3;
    if (t[0] == '-') { nx[s][r] = -1; continue; }
    w[s][r] = t[0] - '0'; mv[s][r] = t[1] == 'R' ? 1 : -1; nx[s][r] = t[2] - 'A';
  }
  long L = 1L << 24; unsigned char *tp = malloc(L); int halts = 0, out = 0; char desc[8192];
  for (int tr = 0; tr < trials; tr++) {
    memset(tp, 0, L); long p = L / 4, q = p; int dl = 0;
    for (const char *x = "11010"; *x; x++) tp[q++] = *x - '0';
    int nb = 1 + xr() % maxb;
    for (int b = 0; b < nb; b++) {
      int nc = 1 + xr() % 3, na = xr() % (maxa + 1), st = stray && (xr() & 1);
      for (int i = 0; i < nc; i++) for (const char *x = "1101010"; *x; x++) tp[q++] = *x - '0';
      if (st) tp[q++] = 1;
      for (int i = 0; i < na; i++) { tp[q++] = 1; tp[q++] = 0; }
      if (dl < 8000) dl += snprintf(desc + dl, sizeof desc - dl, "c^%d %sa^%d ", nc, st ? "1 " : "", na);
    }
    int k = 2 + xr() % maxa; for (int i = 0; i < k; i++) { tp[q++] = 1; tp[q++] = 0; } tp[q++] = 1;
    int s = 2; long long i;
    for (i = 0; i < N; i++) {
      int r = tp[p];
      if (nx[s][r] < 0) { if (++halts <= 10) printf("halt after %lld steps: w = %s k = %d\n", i, desc, k); break; }
      tp[p] = w[s][r]; p += mv[s][r]; s = nx[s][r];
      if (p < 1 || p >= L - 1) { out++; break; }
    }
  }
  printf("trials %d halts %d buffer-exceeded %d\n", trials, halts, out);
  return 0;
}
