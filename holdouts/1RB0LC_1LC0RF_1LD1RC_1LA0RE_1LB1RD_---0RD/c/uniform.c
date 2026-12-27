// How uniform the tape gets: the longest row of blocks 3, or the longest single block, at the end of a trip.
//   gcc -O2 -o uniform uniform.c && ./uniform 243000
// The list program of lean/ListProg.lean from blank tape.  A trip is a step that turns at the right end of the tape.
// Looked at: every one of the first 2,000 trips, then every 97th.  Cells are counted with one 0 per block.
#include <stdio.h>
#include <stdlib.h>
static int *s, *x;       // the stack and the other blocks, the next one last
static long ns, nx;
static int get(int *a, long *n) { return *n ? a[--*n] : 0; }
int main(int argc, char **argv) {
  long trips = argc > 1 ? atol(argv[1]) : 27000, done = 0, stops = 0, next = 1000, longest = 0, m = 3;
  s = malloc(1L << 28); x = malloc(1L << 28);          // room for 6.7e7 runs each, far more than used
  s[ns++] = 1;
  while (done < trips) {
    long c, n; int end = 0;
    stops++;
    if (m == 3) { c = get(s, &ns); n = get(x, &nx) + 4; }
    else {
      s[ns++] = 1; s[ns++] = 0; s[ns++] = 0;
      for (long a = m - 4;; a = get(x, &nx)) {
        for (long j = 0; j < a / 2; j++) s[ns++] = 1;
        if (a % 2 == 0) break;
        if (!nx) end = 1;
        s[ns++] = get(x, &nx) + 2;
      }
      if (!nx) end = 1;
      c = get(s, &ns); n = get(x, &nx) + 1;
    }
    for (;;) {
      long d = get(s, &ns), e = get(s, &ns);
      if (d % 2 == 0) { s[ns++] = e + 1; m = n + c + d + 1; break; }
      x[nx++] = n + c + d - 1; c = e; n = 2;
    }
    if (m == 4 && !nx) { puts("halt"); return 0; }
    if (!end) continue;
    done++;
    if (done < 2000 || done % 97 == 0)
      for (long i = 0, row = 0; i < nx; i++) {
        row = x[i] == 3 ? row + 4 : 0;
        if (x[i] + 1 > longest) longest = x[i] + 1;
        if (row > longest) longest = row;
      }
    if (done == next || done == trips) {
      long w = 0;
      for (long i = 0; i < nx; i++) w += x[i] + 1;
      printf("trips %ld, stops %ld: %ld blocks, %ld cells, longest uniform stretch so far %ld cells\n", done, stops, nx, w, longest);
      fflush(stdout);
      next *= 3;
    }
  }
}
