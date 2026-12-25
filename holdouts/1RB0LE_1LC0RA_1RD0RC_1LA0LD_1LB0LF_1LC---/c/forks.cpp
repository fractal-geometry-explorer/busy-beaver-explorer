// Every fork of the run (lean/Fork.lean), counted by the cells that follow it.
// A fork: state C, 1110 from the head's cell on, 110 before the head.  Safe: then 0, 1100 or 10100.
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// g++ -O2 -o forks forks.cpp && ./forks START STEPS
#include <cstdio>
#include <cstdlib>
static const int N = 1 << 20;
static unsigned char t[N];
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]), h = N / 2;
  long steps = atof(v[2]), safe[3] = {0}, unsafe = 0;
  for (long k = 0; k < steps; k++) {
    const unsigned char *p = t + h;
    if (s == 2 && p[0] && p[1] && p[2] && !p[3] && !p[-1] && p[-2] && p[-3]) {
      if (!p[4]) safe[0]++;
      else if (p[5] && !p[6] && !p[7]) safe[1]++;
      else if (!p[5] && p[6] && !p[7] && !p[8]) safe[2]++;
      else unsafe++;
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("halt after %ld steps\n", k); return 0; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h < 16 || h > N - 16) { printf("tape too short\n"); return 1; }
  }
  printf("safe: 0 %ld, 1100 %ld, 10100 %ld; unsafe %ld\n", safe[0], safe[1], safe[2], unsafe);
}
