/* rlesnap: run a two-symbol machine from blank tape and print the tape, run-length compressed, at chosen events.
 *
 * usage: rlesnap MACHINE STEPS MODE EVERY START PERIODS
 *   MODE   L / R: the head sets a new left / right record;  l / r: the head arrives at the leftmost / rightmost
 *          visited cell (records included)
 *   EVERY  print every EVERY-th event;  START  ignore events before this step;  PERIODS  e.g. "3,2": words of
 *          these lengths repeated 3 or more times are printed as (w)^k (the head's cell is never inside a repeat)
 *   environment: PREFIX=0101..  print only when the visited tape starts with these cells;  START_STATE=B  start
 *          in another state (the same table started elsewhere).
 * output per event: "step headpos |tape" with the head's state letter written just before the cell it reads;
 * "HALT step state" and the tape if a halting transition is met.  Used by the holdouts' py/levels.py-style scripts.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 26)
static unsigned char tp[N];
static int per[8], np = 0;
static char *PFX = 0;

static int pmatch(long lo, long hi) {
  if (!PFX) return 1;
  long n = strlen(PFX);
  if (lo + n - 1 > hi) return 0;
  for (long i = 0; i < n; i++)
    if (tp[lo + i] != PFX[i] - '0') return 0;
  return 1;
}

static void out(long lo, long hi, long p, int s) {
  long i = lo;
  while (i <= hi) {
    int bp = 0; long bk = 0;
    if (i != p)
      for (int j = 0; j < np; j++) {
        int q = per[j]; long k = 1;
        while (i + (k + 1) * q - 1 <= hi) {
          int ok = 1;
          for (int r = 0; r < q; r++) if (tp[i + k * q + r] != tp[i + r]) { ok = 0; break; }
          if (!ok) break;
          if (p >= i + k * q && p < i + (k + 1) * q) break;
          k++;
        }
        if (p >= i && p < i + q) k = 0;
        if (k >= 3 && k * q > bk * bp) { bk = k; bp = q; }
      }
    if (bp) {
      putchar(' '); putchar('(');
      for (int r = 0; r < bp; r++) putchar('0' + tp[i + r]);
      printf(")^%ld ", bk); i += bk * bp;
    } else {
      if (i == p) putchar('A' + s);
      putchar('0' + tp[i]); i++;
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: rlesnap MACHINE STEPS MODE EVERY START PERIODS\n"); return 2; }
  const char *m = argv[1]; long long T = (long long)atof(argv[2]); char mode = argv[3][0];
  long every = atol(argv[4]); double start = atof(argv[5]);
  for (char *t = strtok(argv[6], ","); t && np < 8; t = strtok(NULL, ",")) per[np++] = atoi(t);
  PFX = getenv("PREFIX");
  int W[6][2], D[6][2], NS[6][2];
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      const char *c = m + s * 7 + r * 3;
      if (c[0] == '-') { NS[s][r] = -1; W[s][r] = 0; D[s][r] = 0; }
      else { W[s][r] = c[0] - '0'; D[s][r] = c[1] == 'R' ? 1 : -1; NS[s][r] = c[2] - 'A'; }
    }
  long p = N / 2, lo = p, hi = p; long cnt = 0;
  int s = getenv("START_STATE") ? getenv("START_STATE")[0] - 'A' : 0;
  for (long long t = 0; t < T; t++) {
    int r = tp[p], ns = NS[s][r];
    if (ns < 0) { printf("HALT %lld %c |", t, 'A' + s); out(lo, hi, p, s); putchar('\n'); return 0; }
    tp[p] = W[s][r]; p += D[s][r]; s = ns;
    int ev = 0;
    if (p < lo) { lo = p; if (mode == 'L' || mode == 'l') ev = 1; }
    else if (p > hi) { hi = p; if (mode == 'R' || mode == 'r') ev = 1; }
    else if (mode == 'l' && p == lo) ev = 1;
    else if (mode == 'r' && p == hi) ev = 1;
    if (ev && t + 1 >= start && pmatch(lo, hi) && cnt++ % every == 0) {
      printf("%lld %ld |", t + 1, p - N / 2); out(lo, hi, p, s); putchar('\n');
    }
    if (p < 2 || p > N - 3) { printf("OUT %lld\n", t + 1); return 1; }
  }
  return 0;
}
