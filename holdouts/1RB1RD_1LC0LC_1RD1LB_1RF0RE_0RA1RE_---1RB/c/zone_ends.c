/* zone_ends: how the old zone of 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB ends once it is disturbed.
 *
 *   zone_ends STATE K OFFSET LIMIT     cut the stranded block to K cells and run until a sweep leaves the word
 *   zone_ends STATE alone              feed the old zone the undisturbed stream of the block only
 *
 * STATE is the line written by lean/SiblingDump.lean in the folder of 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA:
 * "t n 0 Z", Z the word behind the growing block, head side first. A sweep is one event through the cells of Z
 * (lean/Cascade.lean there): F flips a cell and stops; P0 leaves a 1 as P1, and turns into F at a 0; P1 flips the cell and goes on as
 * P(old bit). An F that leaves the word is a halt, a P that leaves it is a reset.
 * Z = new zone, stranded block (period 3), old zone. The block has 8,284 cells, far too many to wait for. With K cells
 * left (K = 1 mod 3, so that the phase stays) the disturbance from the new zone gets through soon. OFFSET sweeps are first
 * run on the new zone alone, to get different streams. This is a model of the machine, not its run.
 * Build: gcc -O3 -o zone_ends zone_ends.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { F, P0, P1, NONE };
static unsigned char Z[1 << 20], Y[1 << 20];

/* one event through cells [0, m); *reach is set to the number of cells it entered; returns what leaves */
static int feed(unsigned char *z, long m, int e, long *reach) {
  long j = 0;
  for (; j < m; j++) {
    if (e == F) { z[j] ^= 1; *reach = j + 1; return NONE; }
    if (e == P0) e = z[j] ? P1 : F;
    else { e = z[j] ? P1 : P0; z[j] ^= 1; }
  }
  *reach = m;
  return e;
}
int main(int argc, char **argv) {
  unsigned long long t, n; long rest, L = 0, A = 0, B = 0, r; int ch;
  FILE *f = argc >= 3 ? fopen(argv[1], "r") : NULL;
  if (!f || fscanf(f, "%llu %llu %ld ", &t, &n, &rest) != 3 || rest) { fprintf(stderr, "usage: zone_ends STATE K OFFSET LIMIT | STATE alone\n"); return 2; }
  while ((ch = fgetc(f)) == '0' || ch == '1') Z[L++] = ch - '0';
  for (long i = 0; i < L;) { long j = i; while (j + 3 < L && Z[j + 3] == Z[j]) j++; if (j + 3 - i > B - A) { A = i; B = j + 3; } i = j + 1; }
  int phase = n % 3;
#define NEXT (phase = (phase + 1) % 3, phase != 0 ? P1 : P0) /* the letter of the growing block: 0 iff n = 2 mod 3 */
  if (!strcmp(argv[2], "alone")) {
    long tick = 0;
    for (long i = 0;; i++) {
      int e = (i % 3 == 0) ? P0 : P1; /* the stream the block lets through: 0 1 1 0 1 1 ... (c/window.c, DUMP) */
      tick++; e = feed(Z + B, L - B, e, &r);
      if (e != NONE) { printf("old zone alone: %ld cells, first event that leaves: tick %ld, %s\n", L - B, tick, e == F ? "HALT" : "RESET"); return 0; }
    }
  }
  if (argc < 5) return 2;
  long K = atol(argv[2]), m = 0; unsigned long long off = strtod(argv[3], 0), limit = strtod(argv[4], 0), in = 0;
  if (K < 0 || (B - A - K) % 3) { fprintf(stderr, "K must be %ld mod 3\n", (B - A) % 3); return 2; }
  for (long i = 0; i < A + K; i++) Y[m++] = Z[i];
  for (long i = B; i < L; i++) Y[m++] = Z[i];
  for (unsigned long long s = 0; s < off; s++) feed(Y, A, NEXT, &r);
  for (unsigned long long s = 1; s <= limit; s++) {
    int e = feed(Y, m, NEXT, &r);
    if (r > A + K) in++;
    if (e != NONE) { printf("block cut to %ld cells, offset %llu: %s at sweep %llu, after %llu events into the old zone\n", K, off, e == F ? "HALT" : "RESET", s, in); return 0; }
  }
  printf("block cut to %ld cells, offset %llu: nothing left in %llu sweeps, %llu events into the old zone\n", K, off, limit, in);
  return 0;
}
