/* tapesteps: run a 2-symbol machine from blank tape and print, at each requested step count (read from stdin, ascending),
   the state and the tape around the head: "steps state left|right" where left is the cells left of the head and right
   starts at the head, both trimmed of blanks at the far ends.  Used to check accelerated simulators cell by cell.
   usage: tapesteps MACHINE < steps.txt */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  const char *m = argv[1]; int ns = (strlen(m) + 1) / 7;
  int W[8][2], D[8][2], N[8][2];
  for (int q = 0; q < ns; q++) for (int b = 0; b < 2; b++) {
    const char *t = m + 7 * q + 3 * b;
    if (t[0] == '-') { N[q][b] = -1; W[q][b] = 0; D[q][b] = 0; continue; }
    W[q][b] = t[0] - '0'; D[q][b] = t[1] == 'R' ? 1 : -1; N[q][b] = t[2] - 'A';
  }
  long L = 1L << 28; unsigned char *tp = calloc(L, 1); long p = L / 2, mn = p, mx = p; int q = 0; long long s = 0, tgt;
  while (scanf("%lld", &tgt) == 1) {
    while (s < tgt) {
      int b = tp[p];
      if (N[q][b] < 0) { printf("%lld HALT\n", s); return 0; }
      tp[p] = W[q][b]; p += D[q][b]; q = N[q][b]; s++;
      if (p < mn) mn = p; if (p > mx) mx = p;
      if (p <= 0 || p >= L - 1) { printf("OUT\n"); return 1; }
    }
    long a = mn, z = mx; while (a < p && !tp[a]) a++; while (z >= p && !tp[z]) z--;
    printf("%lld %c ", s, 'A' + q);
    for (long i = a; i < p; i++) putchar('0' + tp[i]);
    putchar('|');
    for (long i = p; i <= z; i++) putchar('0' + tp[i]);
    putchar('\n'); fflush(stdout);
  }
  return 0;
}
