/* bytesim: exact direct run from blank tape on a tape of 8-cell blocks (one byte each).
 *
 *   bytesim MACHINE MAX_STEPS
 *
 * For each (state, byte, side of entry) a table holds the run of the machine inside that block until the head leaves
 * it: the new byte, the side of exit, the new state and the number of steps, or that the machine halts inside (with
 * the steps to the halting transition), or that it never leaves (then it never halts).  The run is then one table
 * lookup per block crossing, so the step count is exact (bbchallenge count: the halting transition is a step) and the
 * run stops within one block crossing after MAX_STEPS.  Prints one line:
 *   "halted STEPS" | "running STEPS ONES CELLS" | "loops STEPS" (stuck inside one block: does not halt)
 * Bit i of a byte is cell i of the block, counted from the left.  Checked against tools/c/tmrun.c.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint8_t nb, ns, side, kind; uint32_t steps; } Ent;   /* kind 0 exit, 1 halt, 2 loop */
static Ent T[8][256][2];
static int wr[8][2], dr[8][2], nx[8][2], ns;
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bytesim MACHINE MAX_STEPS\n"); return 2; }
  const char *M = argv[1]; unsigned long long MAX = strtoull(argv[2], 0, 10);
  if (argv[2][strspn(argv[2], "0123456789")]) MAX = (unsigned long long)atof(argv[2]);
  ns = (strlen(M) + 1) / 7;
  for (int s = 0; s < ns; s++) for (int y = 0; y < 2; y++) { const char *t = M + 7 * s + 3 * y;
    if (t[2] == '-') nx[s][y] = -1; else { wr[s][y] = t[0] - '0'; dr[s][y] = t[1] == 'R' ? 1 : -1; nx[s][y] = t[2] - 'A'; } }
  for (int s = 0; s < ns; s++) for (int b = 0; b < 256; b++) for (int sd = 0; sd < 2; sd++) {
    int cell[8]; for (int i = 0; i < 8; i++) cell[i] = (b >> i) & 1;
    int p = sd ? 7 : 0, q = s; uint32_t n = 0; Ent e; e.kind = 2;
    while (n < 200000) {                      /* 6 states * 8 positions * 256 contents = 12288 configurations */
      int y = cell[p]; if (nx[q][y] < 0) { e.kind = 1; n++; break; }
      cell[p] = wr[q][y]; p += dr[q][y]; q = nx[q][y]; n++;
      if (p < 0) { e.kind = 0; e.side = 0; break; } if (p > 7) { e.kind = 0; e.side = 1; break; } }
    e.steps = n; e.ns = q; e.nb = 0; for (int i = 0; i < 8; i++) e.nb |= cell[i] << i; T[s][b][sd] = e; }
  size_t W = (size_t)1 << 31; uint8_t *tp = calloc(W, 1); if (!tp) { fprintf(stderr, "no memory\n"); return 2; }
  size_t h = W / 2, lo = h, hi = h; int q = 0, sd = 0; unsigned long long n = 0;
  while (n < MAX) {
    Ent *e = &T[q][tp[h]][sd];
    if (e->kind) { n += e->steps; printf("%s %llu\n", e->kind == 1 ? "halted" : "loops", n); return 0; }
    tp[h] = e->nb; n += e->steps; q = e->ns;
    if (e->side) { h++; sd = 0; if (h > hi) { hi = h; if (h >= W - 1) { printf("edge %llu\n", n); return 3; } } }
    else { h--; sd = 1; if (h < lo) { lo = h; if (h == 0) { printf("edge %llu\n", n); return 3; } } } }
  unsigned long long ones = 0; for (size_t i = lo; i <= hi; i++) ones += __builtin_popcount(tp[i]);
  printf("running %llu %llu %llu\n", n, ones, (unsigned long long)(hi - lo + 1) * 8);
  return 0; }
