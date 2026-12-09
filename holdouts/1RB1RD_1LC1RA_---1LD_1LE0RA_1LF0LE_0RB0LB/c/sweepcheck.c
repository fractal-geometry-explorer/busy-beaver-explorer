/* sweepcheck V1 NV N0 [PAIRS]
 * 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB from blank tape.  A visit: the head extends the tape to the right in
 * state B.  The tape is then  X 1 (01011101)^n B> 0^inf  (n maximal).  At every visit this program checks
 *   (a) the cell left of the block is 1;
 *   (b) the hypothesis of the Lean theorem `sweep` (lean/Macro.lean) for the coming sweep: after the leftward
 *       crossing of the block the head is in state C on that 1, and the first time it comes back to the second cell
 *       of the block it is in state A, moving right (so the region run never looked at the rest of the block);
 *   (c) with PAIRS > 0: the first PAIRS pairs of X 1, read leftwards from the block, are pairs (x,1)
 *       (every second cell, starting with the 1 next to the block, is 1), or up to the far end.
 * The run is exact up to visit V1; from then on the block is cut to N0 + (n-N0) mod 4 words at every visit (the
 * sweep map does not depend on n: theorem `sweep`).  Prints the counts, the visits and steps, and any failure. */
#include <stdio.h>
#include <stdlib.h>
#define CAP (1L<<27)
static const char *M = "1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB";
static int W[6][2], D[6][2], S[6][2];
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: sweepcheck V1 NV N0 [PAIRS]\n"); return 2; }
  long V1 = atol(argv[1]), NV = atol(argv[2]); int N0 = atoi(argv[3]); long PAIRS = argc > 4 ? atol(argv[4]) : 0;
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) { const char *t = M + 7 * i + 3 * b;
    if (t[0] == '-') S[i][b] = -1; else { W[i][b] = t[0] - '0'; D[i][b] = t[1] == 'R' ? 1 : -1; S[i][b] = t[2] - 'A'; } }
  unsigned char *tp = calloc(CAP, 1); long head = CAP / 2, lo = head, hi = head; int st = 0;
  unsigned long long k = 0; long vis = 0, fa = 0, fb = 0, fc = 0, okb = 0;
  const char *WD = "10111010";
  long bstart = -1; int phase = 0; /* 0: before entering X, 1: in the region run, 2: done */
  for (;;) {
    int y = tp[head]; int ns = S[st][y];
    if (ns < 0) { printf("HALT at visit %ld step %llu\n", vis, k); return 0; }
    tp[head] = W[st][y]; long ph = head; head += D[st][y]; st = ns; k++;
    if (head < lo) lo = head;
    if (head < 3 || head > CAP - 3) { printf("tape overflow\n"); return 1; }
    if (bstart >= 0) {
      if (phase == 0 && head == bstart - 1) { if (st != 2) { fb++; if (fb < 10) printf("visit %ld: entry state %c\n", vis, 'A' + st); } phase = 1; }
      else if (phase == 1 && head == bstart + 1) {
        if (!(st == 0 && ph == bstart)) { fb++; if (fb < 10) printf("visit %ld: return state %c\n", vis, 'A' + st); }
        else okb++;
        phase = 2; }
    }
    if (head > hi) { hi = head; if (st == 1) {
      vis++;
      long q = head - 1, n = 0;
      for (;;) { int ok = 1; for (int j = 0; j < 8; j++) if (tp[q - j] != WD[j] - '0') { ok = 0; break; } if (!ok) break; q -= 8; n++; }
      if (tp[q] != 1) { fa++; if (fa < 10) printf("visit %ld: cell left of the block is 0\n", vis); }
      if (PAIRS) for (long j = 0; j < PAIRS && q - 2 * j > lo; j++) if (tp[q - 2 * j] != 1) { fc++; if (fc < 10) printf("visit %ld: not a pair at %ld\n", vis, j); break; }
      if (vis >= V1 && n > N0) { long n2 = N0 + ((n - N0) % 4), d = (n - n2) * 8;
        for (long u = q + 1; u + d <= head; u++) tp[u] = tp[u + d];
        for (long u = head - d + 1; u <= head; u++) tp[u] = 0;
        head -= d; hi = head; }
      bstart = head - 8 * (n > N0 && vis >= V1 ? N0 + ((n - N0) % 4) : n);  /* first cell of the block */
      phase = 0;
      if (vis >= NV) break; } }
  }
  printf("visits %ld steps %llu (exact to visit %ld, then block cut to %d+ words); span %ld\n", vis, k, V1, N0, hi - lo);
  printf("sweeps of the form of theorem sweep: %ld; failures: block-left cell %ld, sweep form %ld, pairs %ld\n", okb, fa, fb, fc);
  return 0;
}
