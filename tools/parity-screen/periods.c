/* periods.c: how the period of the signal crossing a cell boundary grows with the distance from the start.
 *
 *   periods MACHINE STEPS DEPTH
 *
 * The machine runs from blank tape.  For every boundary between two cells up to DEPTH cells left and right of the start,
 * and for each direction, the states in which the head crosses it are recorded (the first 3,000).  The program prints the
 * largest least period among the boundaries up to depth 12, 25, 50, 100, 200, 400, and how many of them are periodic.
 *
 * Reading (tools/parity-screen/README.md): a side whose cells pass on a running parity has periods that double when the
 * depth doubles; a counter's periods double at every digit; a frozen or repeating side has a constant period.
 */
#include <stdio.h>
#include <stdlib.h>
#define CAP 3000
static const int MARK[6] = {12, 25, 50, 100, 200, 400};

/* Least period of the last two thirds of s (prefix function). */
static int period(const unsigned char *s, int n) {
  static int f[CAP];
  const unsigned char *t = s + n / 3;
  int m = n - n / 3;
  f[0] = 0;
  for (int i = 1, k = 0; i < m; i++) {
    while (k && t[i] != t[k]) k = f[k - 1];
    if (t[i] == t[k]) k++;
    f[i] = k;
  }
  return m - f[m - 1];
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: periods MACHINE STEPS DEPTH\n"); return 2; }
  const char *m = argv[1];
  long steps = atol(argv[2]);
  int span = atoi(argv[3]), write[6][2], dir[6][2], next[6][2];
  for (int q = 0; q < 6; q++)
    for (int b = 0; b < 2; b++) {
      const char *x = m + 7 * q + 3 * b;
      if (x[0] == '-') { write[q][b] = -1; continue; }
      write[q][b] = x[0] - '0'; dir[q][b] = x[1] == 'R' ? 1 : -1; next[q][b] = x[2] - 'A';
    }
  const long width = 1L << 26;
  long pos = width / 2;
  int bonds = 2 * span + 1, state = 0;
  unsigned char *tape = calloc(width, 1), *seq[2] = {malloc((long)bonds * CAP), malloc((long)bonds * CAP)};
  int (*count)[2] = calloc(bonds, sizeof *count);
  for (long s = 0; s < steps && pos > 4 && pos < width - 4; s++) {
    int b = tape[pos];
    if (write[state][b] < 0) { printf("%s HALT %ld\n", m, s + 1); return 0; }
    tape[pos] = write[state][b];
    int d = dir[state][b];
    long bond = (d > 0 ? pos : pos - 1) - width / 2 + span;
    state = next[state][b];
    pos += d;
    if (bond >= 0 && bond < bonds) {
      int r = d > 0 ? 0 : 1, *n = &count[bond][r];
      if (*n < CAP) seq[r][bond * CAP + (*n)++] = state;
    }
  }
  for (int side = 0; side < 2; side++)
    for (int r = 0; r < 2; r++) {
      int most = 0, periodic = 0;
      printf("%s side %c moving %c ", m, side ? 'R' : 'L', "RL"[r]);
      for (int x = 1; x <= span; x++) {
        int i = side ? span + x : span - x, n = count[i][r];
        if (n >= 300) {
          int p = period(seq[r] + (long)i * CAP, n);
          if (p <= n / 4) { periodic++; if (p > most) most = p; }
        }
        for (int k = 0; k < 6; k++) if (x == MARK[k]) printf(" %d:%d/%d", x, most, periodic);
      }
      puts("");
    }
  return 0;
}
