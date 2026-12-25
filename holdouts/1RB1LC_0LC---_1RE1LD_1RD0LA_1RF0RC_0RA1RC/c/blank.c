// blank MACHINE STATE MAXSTEPS < lines "STEP TAPE"
// The plain run from blank tape (start state A).  The first TAPE is looked for: it must appear, from the head to the
// right and with blanks to the left, at a moment when the head has just moved left into STATE onto a cell at or left
// of every cell seen.  That step is printed.  Every later line must then be the exact tape, state and leftmost head
// position, STEP - (first STEP) steps later.      gcc -O2 -o blank blank.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1L << 26)
static int W[12], Mv[12], Nx[12];
static unsigned char t[N];
static char line[1 << 24];
static long long st; static long G;
static int get(void) {
  if (!fgets(line, sizeof line, stdin)) return 0;
  char *a = strtok(line, " \n"), *g = strtok(NULL, " \n"); st = atoll(a); G = strlen(g); if (strlen(a) > 18) return 0;
  while (G && g[G - 1] == '0') G--;
  memmove(line, g, G); for (long i = 0; i < G; i++) line[i] -= '0';
  return 1;
}
int main(int c, char **v) {
  if (c < 4) return 1;
  int ev = v[2][0] - 'A';
  for (int i = 0; i < 12; i++) { char *p = v[1] + i / 2 * 7 + i % 2 * 3; if (p[2] == '-') Nx[i] = -1; else { W[i] = p[0] - '0'; Mv[i] = p[1] == 'R' ? 1 : -1; Nx[i] = p[2] - 'A'; } }
  long h = N / 2, lo = h, hi = h; int s = 0; long long k = 0, max = atof(v[3]), base = -1, want = -1; long ok = 0, bad = 0;
  if (!get()) return 1;
  long long first = st;
  while (k < max) {
    int q = 2 * s + t[h]; if (Nx[q] < 0) { printf("HALT %lld\n", k); break; }
    t[h] = W[q]; h += Mv[q]; s = Nx[q]; k++;
    if (h > hi) hi = h;
    if (h < 64 || h > N - 64) { puts("out of tape"); break; }
    int here = 0;
    if (base < 0) here = Mv[q] < 0 && h <= lo && s == ev && !memcmp(t + h, line, G);
    else if (k == want) here = 1;
    if (h < lo) lo = h;
    if (!here) continue;
    long e = hi; while (e >= h + G && !t[e]) e--;
    int same = s == ev && h <= lo && !memcmp(t + h, line, G) && e < h + G;
    if (base < 0) { if (!same) continue; base = k; printf("first tape at step %lld\n", k); }
    if (same) ok++; else bad++;
    if (!get()) break;
    want = base + st - first;
  }
  printf("%ld tapes equal, %ld different, run to step %lld\n", ok, bad, k);
  return bad > 0 || !ok;
}
