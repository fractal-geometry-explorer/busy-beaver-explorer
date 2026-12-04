/* exc2watch: how close the run of 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA comes to DeepMind's halting doorway.
   DeepMind (cryptids PR 58, M_1RBHHH_1LC0RF_..., theorem exc2_halts) proves that `cfgGen .MD gL ((0, 2) :: GR)`
   halts for all gL, GR: state D on a 0 (the first cell of the left part, which is in its block form) with the
   tape right of the head `0 1 1 1 0...` (encGen ((0,2) :: GR)).  This counts, for every step at which D reads a 0,
   the word right of the head: 0 1^m 0 for m = 1..7 (the doorway is m = 3), or other.
   usage: exc2watch STEPS */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define N (1u<<24)
static uint8_t t[N];
int main(int argc, char **argv) {
  const char *m = "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA";
  long long S = (long long)atof(argv[1]);
  int wr[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    const char *x = m + 7 * s + 3 * r;
    if (x[2] == '-') { nx[s][r] = -1; continue; }
    wr[s][r] = x[0] - '0'; mv[s][r] = x[1] == 'R' ? 1 : -1; nx[s][r] = x[2] - 'A';
  }
  long long hist[10] = {0}, first[10]; for (int i = 0; i < 10; i++) first[i] = -1;
  long p = N / 2; int st = 0;
  for (long long k = 0; k < S; k++) {
    int r = t[p];
    if (st == 3 && r == 0) {
      int j = 0; long q = p + 1;
      if (t[q] == 0) { q++; while (t[q] == 1 && j < 8) { j++; q++; } }
      int b = (j >= 1 && j <= 7 && t[q] == 0 && t[p + 1] == 0) ? j : 0;
      hist[b]++; if (first[b] < 0) first[b] = k;
    }
    if (nx[st][r] < 0) { printf("HALT at step %lld\n", k + 1); break; }
    t[p] = wr[st][r]; p += mv[st][r]; st = nx[st][r];
    if (p < 16 || p > (long)N - 16) { fprintf(stderr, "tape\n"); return 1; }
  }
  printf("D reading 0, right of head 0 1^m 0 (doorway m = 3), %lld steps:\n", S);
  for (int i = 1; i <= 7; i++) printf("  m=%d: %lld (first at step %lld)\n", i, hist[i], first[i]);
  printf("  other: %lld\n", hist[0]);
  return 0;
}
