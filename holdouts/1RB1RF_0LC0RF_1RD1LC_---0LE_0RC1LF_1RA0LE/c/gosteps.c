/* gosteps.c: the step count that lean/Long.lean proves. It makes the moves of `go` in lean/Cost.lean from Ph.g 0 1
   (step 6 of the run from blank tape): a whole sweep where there is one (from e L J R with J >= 2 and R >= 3,
   k = min(J - 1, (R - 1) / 2) sweep steps in 2k^2 + (4(J - 1 - k) + 12)k steps), else one case of the frame map
   `next` with its step count (framemap_cases.h, generated from the Lean files by py/gen_c.py). It prints the machine
   steps after N moves, counted exactly in 128 bits.

     gcc -O2 -o gosteps holdouts/1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE/c/gosteps.c && ./gosteps 4000000000   (40 s) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
#include "framemap_cases.h"

int main(int argc, char **argv) {
  unsigned long long N = argc > 1 ? strtoull(argv[1], 0, 10) : 4000000000ULL;
  (void)CASE_NAME;
  int kind = (int)(strchr(KNAME, 'g') - KNAME);
  const int KE = (int)(strchr(KNAME, 'e') - KNAME);
  u64 x[3] = {0, 1, 0};
  u128 steps = 6;
  for (unsigned long long n = 0; n < N; n++) {
    if (kind == KE && x[1] >= 2 && x[2] >= 3) {
      u64 J = x[1], R = x[2], k = J - 1;
      if ((R - 1) / 2 < k) k = (R - 1) / 2;
      steps += 2 * (u128)k * k + (4 * (u128)(J - 1 - k) + 12) * k;
      x[0] += 2 * k; x[1] -= k; x[2] -= 2 * k;
      if (x[0] >> 60) { printf("overflow\n"); return 1; }
      continue;
    }
    u64 dt; int halt;
    if (lean_next(&kind, x, &dt, &halt) < 0) { printf("no case\n"); return 1; }
    steps += dt;
    if (halt) { printf("halt at move %llu\n", n + 1); return 1; }
  }
  char buf[64]; int p = 63; buf[p] = 0;
  do { buf[--p] = '0' + (int)(steps % 10); steps /= 10; } while (steps);
  printf("%llu moves: %s steps\n", N, buf + p);
  return 0;
}
