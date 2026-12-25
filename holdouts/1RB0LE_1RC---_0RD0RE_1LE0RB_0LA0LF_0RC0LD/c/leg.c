// leg MACHINE STATE < lines "TAPE TARGET"
// Start in STATE on the first cell of TAPE (blank elsewhere) and run until the head has just moved left into STATE
// onto a cell at or left of every cell seen, with the tape from there on equal to TARGET.  Prints the number of
// steps, or "HALT steps", or "END".  TARGET "-" means: run until it halts.      gcc -O2 -o leg leg.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1L << 22)
static int W[6][2], Mv[6][2], Nx[6][2];
static unsigned char t[N];
static char line[1 << 22];
int main(int c, char **v) {
  if (c < 3) return 1;
  int ev = v[2][0] - 'A';
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
    char *p = v[1] + i * 7 + b * 3;
    if (p[2] == '-') Nx[i][b] = -1; else { W[i][b] = p[0] - '0'; Mv[i][b] = p[1] == 'R' ? 1 : -1; Nx[i][b] = p[2] - 'A'; }
  }
  while (fgets(line, sizeof line, stdin)) {
    char *a = strtok(line, " \n"), *g = strtok(NULL, " \n");
    long L = strlen(a), G = strlen(g), h = N / 2, lo = h, hi = h + L; int s = ev, halt = g[0] == '-';
    while (G && g[G - 1] == '0') G--;
    memset(t, 0, N);
    for (long i = 0; i < L; i++) t[h + i] = a[i] - '0';
    for (long i = 0; i < G; i++) if (!halt) g[i] -= '0';
    long long k = 0, max = 20000000000LL; int done = 0;
    while (k < max) {
      int b = t[h]; if (Nx[s][b] < 0) { printf("HALT %lld\n", k); done = 1; break; }
      int mv = Mv[s][b]; t[h] = W[s][b]; h += mv; s = Nx[s][b]; k++;
      if (h > hi) hi = h;
      if (h < 64 || h > N - 64) break;
      if (mv < 0 && h <= lo) {
        lo = h;
        if (s == ev && !halt && !memcmp(t + h, g, G)) {
          long e = hi; while (e >= h + G && !t[e]) e--;
          if (e < h + G) { printf("%lld\n", k); done = 1; break; }
        }
      }
    }
    if (!done) printf("END\n");
  }
  return 0;
}
