/* moves STEPS: runs the machine by the seven moves of lean/Moves.lean (README, "The whole machine as seven moves"), adds up the steps each move stands for, and
 * compares the whole tape with a cell-by-cell run stopped at the same step.  Prints how often each move is used. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char B;
int main(int c, char **v) {
  long S = atof(v[1]), n = 1 << 25, k = 7, use[8] = {0}, maxj = 0;
  B *t = calloc(n, 1), *u = calloc(n, 1);
  long p = n / 2 + 3;           /* first cell to the right of the head's boundary: goR reads t[p], goL reads t[p-1] */
  t[p - 1] = 1; t[p - 4] = 1;   /* goR (1001 blank) blank, 7 steps after the start */
  int left = 0;
  while (k < S) {
    if (left) {
      if (!t[p - 1]) { t[p - 1] = 1; left = 0; k += 1; use[0]++; }
      else if (!t[p - 2]) { p -= 2; t[p] = 1; t[p + 1] = 0; k += 2; use[1]++; }
      else { t[p - 1] = 0; t[p - 2] = 0; p -= 3; left = 0; k += 2; use[2]++; }
    } else {
      if (t[p] && !t[p + 1]) { t[p] = 0; t[p + 1] = 1; p += 2; k += 2; use[3]++; }
      else if (!t[p] && t[p + 1]) { t[p] = 1; t[p + 1] = 0; p += 2; k += 2; use[4]++; }
      else if (t[p]) { t[p + 1] = 0; left = 1; k += 3; use[5]++; }
      else if (!t[p + 2]) { t[p] = 1; t[p + 2] = 1; left = 1; k += 7; use[6]++; }
      else {
        long j = 0; while (t[p - 1 - j]) j++;
        if (!t[p - 2 - j]) { printf("HALT at the move after step %ld\n", k); return 0; }
        t[p] = t[p + 1] = 1; t[p - 1 - j] = 1; p -= j + 3; k += 7 + j; use[7]++; if (j > maxj) maxj = j;
      }
    }
  }
  const char *m = "1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
  long q = n / 2; int s = 0;
  for (long i = 0; i < k; i++) { const char *a = m + s * 7 + u[q] * 3; if (a[0] == '-') { puts("HALT"); return 1; } u[q] = a[0] - '0'; q += a[1] == 'R' ? 1 : -1; s = a[2] - 'A'; }
  int ok = !memcmp(t, u, n) && q == (left ? p - 1 : p) && s == (left ? 4 : 3);
  printf("step %ld: %s\nL1 %ld L2 %ld L3 %ld R1 %ld R2 %ld R3 %ld R4 %ld R5 %ld (most ones in R5: %ld)\n", k, ok ? "tape, head and state agree" : "MISMATCH",
         use[0], use[1], use[2], use[3], use[4], use[5], use[6], use[7], maxj);
  return !ok;
}
