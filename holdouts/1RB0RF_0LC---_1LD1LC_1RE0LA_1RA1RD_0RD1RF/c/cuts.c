/* The run of the list rules of lean/Runs.lean from blank tape: gcc -O2 -o cuts cuts.c && ./cuts 2e10 A   (75 s; start state A, C, D or E; the four holdouts with this table)
   Lists are stacks, nearest run on top; an empty stack reads as zeros. Counts the cuts (a turn at a run of length 1, which leaves
   two 0s side by side in the tape) by the next runs on the right, and stops at a halt or at a cut in front of a 0. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned u;
static long P[10][10]; static u *l, *r; static long nl, nr, H[8];
#define CAP (1L << 30)
static inline u pl(void) { return nl ? l[--nl] : 0; }
static inline u pr(void) { return nr ? r[--nr] : 0; }
static inline void sl(u x) { l[nl++] = x; }
static inline void sr(u x) { r[nr++] = x; }
int main(int c, char **v) {
  long N = c > 1 ? atof(v[1]) : 1e9, i; char q = c > 2 ? *v[2] : 'A'; unsigned __int128 t = 0; long a_reads = 0;
  l = malloc(CAP * sizeof(u)); r = malloc(CAP * sizeof(u));
  for (i = 0; i < N; i++) {
    if (nl > CAP - 9 || nr > CAP - 9) { puts("list too long"); return 1; }
    if (q == 'C') { u n = pl();
      if (!n) { u m = pl(); sl(m + 2); q = 'D'; t += 3; }
      else if (n == 1) { u m = pl(), a = pr(); sr(a + 1); sr(m + 1); t += 5 + m; }
      else { sl(n - 2); sr(1); t += 8; } }
    else if (q == 'D') { u p = pl(), a = pr();
      if (!a) { sl(p + 1); q = 'E'; t++; }
      else if (!p) { u k = pl();
        if (a == 1) { u x = nr ? r[nr-1] : 0, y = nr > 1 ? r[nr-2] : 0;
          if (!nr) H[0]++; else if (x == 2 && y == 2) H[1]++; else if (y == 2 && (x == 1 || x == 3)) H[2]++; else if (x) { H[3]++; P[x<9?x:9][y<9?y:9]++; }
          else { long j = nr; while (j && !r[j-1]) j--; if (j) { printf("cut in front of a 0 at rule %ld\n", i); return 2; } H[0]++; } }
        sr(a - 1); sr(k + 1); q = 'C'; t += 4 + k; }
      else { sl(p - 1); sl(0); sl(0); sr(a - 1); t += 3; } }
    else if (q == 'E') { u p = pl(), a = pr(); sl(p + 1); t++; if (!a) q = 'A'; else { sr(a - 1); q = 'D'; } }
    else { u p = pl(), a = pr(); a_reads++;
      if (a) { sl(p); sl(a - 1); sl(0); q = 'D'; t += a + 1; }
      else { if (pr()) { printf("HALT at rule %ld\n", i); return 3; } sr(p + 1); q = 'C'; t += p + 3; } } }
  printf("%ld rules, %.6Le machine steps, no halt. A reads: %ld. Cuts before 2 2: %ld, before 1 2 or 3 2: %ld, before another run: %ld, at the end of the tape: %ld\n",
         i, (long double)t, a_reads, H[1], H[2], H[3], H[0]);
  for (int x=0;x<10;x++)for(int y=0;y<10;y++)if(P[x][y])printf("other cut before %d %d: %ld\n",x,y,P[x][y]);
}
