/* How does the head visit the end of the tape on SIDE (R or L)?  Direct simulation from blank tape.
 *
 * usage: gcc -O2 -o side side.c && ./side TM SIDE STEPS
 * prints: TM, SIDE, cells visited, step of the last new cell on SIDE, new cells on SIDE in the second half of the run, and
 * the smallest distance between the head and that end in the second half */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  if (argc < 4) return 3;
  const char *m = argv[1];
  int right = argv[2][0] == 'R', W[12], D[12], Q[12];
  long S = atol(argv[3]), N = 3000000000L, o = N / 2, x = o, mx = o, mn = o, last = 0, fresh = 0, near = N, n;
  for (int k = 0; k < 12; k++) {
    const char *p = m + 7 * (k / 2) + 3 * (k % 2);
    Q[k] = -1;
    if (p[0] == '-') continue;
    W[k] = p[0] - '0';
    D[k] = (p[1] == 'R') == right ? 1 : -1; /* mirrored for SIDE = L, so that the end is at mx */
    Q[k] = (p[2] - 'A') * 2;
  }
  unsigned char *t = calloc(N, 1);
  if (!t) return 1;
  int s = 0;
  for (n = 0; n < S; n++) {
    if (x > mx) { mx = x; last = n; fresh += n > S / 2; }
    else if (x < mn) mn = x;
    if (n > S / 2 && mx - x < near) near = mx - x;
    if (x < 10 || x > N - 10) { printf("%s %s edge\n", m, argv[2]); return 2; }
    int k = s | t[x];
    if (Q[k] < 0) { printf("%s %s HALT %ld\n", m, argv[2], n); return 0; }
    t[x] = W[k];
    x += D[k];
    s = Q[k];
  }
  printf("%s %s %ld %ld %ld %ld\n", m, argv[2], mx - mn + 1, last, fresh, near);
}
