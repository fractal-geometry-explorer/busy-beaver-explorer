/* The block machine of lean/Replay.lean from blank tape: prints the configuration after every MOVES moves, as a Lean term, with the steps
 * of the leg.   ./legs MOVES LEGS
 * Chains are stored from the far end to the head as (p, z): 1 (0 1)^p and z zeros; the farthest one has z = -1 (blank tape behind it). */
#include <stdio.h>
#include <stdlib.h>
#define CAP 100000
static long L[CAP], P[CAP], Z[CAP], c = 3, g = 0;
static int nL = 0, nR = 0, isD = 1;

static long pop(void) { return nL ? L[--nL] : 0; }

static int push(long p) {
  if (g == 0) { if (nR) return 0; P[0] = p; Z[0] = -1; nR = 1; return 1; }
  if (!nR) return 0;
  if (g == 2) { P[nR - 1] += p + 1; return 1; }
  P[nR] = p; Z[nR++] = g - 1;
  return 1;
}

/* One move: its steps, or 0 where the block machine has none. */
static long next(void) {
  long t;
  if (isD) {
    if (c % 2) { t = c + 5; if (!push(c / 2)) return 0; isD = 0; c = 1; g = 0; return t; }
    if (!c || !push(c / 2 - 1)) return 0;
    g = pop() + 1; t = c + 8 + g; c = pop() + 3;
    return t;
  }
  if (!nR) return 0;
  long p = P[nR - 1], z = Z[nR - 1];
  if (z == -1) { L[nL++] = c + 1; isD = 1; c = 2 * p + 2; g = 0; nR = 0; return 2 * p + 4; }
  if (nR < 2 || z == 1 || z == 3) return 0;
  nR--;
  if (z == 2) { L[nL++] = c + 1; c = 2 * p + 1; return 2 * p + 3; }
  if (z > 3) { L[nL++] = c + 1; isD = 1; c = 2 * p + 2; g = z - 3; return 2 * p + 4; }
  if (p == 0) {
    if (c % 2 == 0) return 0;
    P[nR - 1] += c / 2; g = pop() + 1; t = c + 8 + g; c = pop() + 3; isD = 1;
    return t;
  }
  t = 4 * p + 4; isD = 1; c += 4;
  if (P[nR - 1]) { P[nR - 1]--; g = 2 * p - 1; return t; }
  if (Z[nR - 1] != -1) return 0;
  nR = 0; g = 0;
  return t;
}

static void print(void) {
  printf("⟨%s, [", isD ? "true" : "false");
  for (int i = nL; i-- > 0;) printf("%ld%s", L[i], i ? ", " : "");
  printf("], %ld, %ld, ", c, g);
  for (int i = nR; i-- > 0;) if (Z[i] == -1) printf("(.last %ld", P[i]); else printf("(.ch %ld %ld ", P[i], Z[i]);
  if (!nR) printf(".nil");
  for (int i = nR; i-- > 0;) printf(")");
  printf("⟩\n");
}

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  long moves = atol(argv[1]);
  int legs = atoi(argv[2]);
  for (int i = 0; i < legs; i++) {
    long steps = 0;
    for (long n = 0; n < moves; n++) { long t = next(); if (!t) { printf("stop after %ld moves of leg %d\n", n, i); return 1; } steps += t; }
    printf("%ld ", steps);
    print();
    fflush(stdout);
  }
}
