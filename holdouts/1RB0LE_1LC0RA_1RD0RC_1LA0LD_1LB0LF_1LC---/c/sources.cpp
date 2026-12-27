// The four sources of lean/Source.lean, counted in the run, and how often each part of them occurs without the rest.
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// g++ -O2 -o sources sources.cpp && ./sources START STEPS
#include <cstdio>
#include <cstdlib>
static const int N = 1 << 20;
static unsigned char t[N];
static int h = N / 2;
static bool L(const char *w) { for (int j = 1; *w; w++, j++) if (t[h - j] != *w - '0') return false; return true; }  // nearest first
static bool R(const char *w) { for (int j = 0; *w; w++, j++) if (t[h + j] != *w - '0') return false; return true; }
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]);
  long steps = atof(v[2]), cw[2] = {0}, dw[2] = {0}, cr = 0, dr = 0, found = 0;
  for (long k = 0; k < steps; k++) {
    if (s == 2 && R("0110")) {
      bool a = L("01001011"), b = L("01000001"), r = R("01101");
      cw[0] += a; cw[1] += b; cr += r; found += (a || b) && r;
    } else if (s == 3 && R("10010")) {
      bool a = L("01001011"), b = L("01000001");
      dr++; dw[0] += a; dw[1] += b; found += a || b;
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("halt after %ld steps\n", k); return 0; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h < 16 || h > N - 16) { printf("tape too short\n"); return 1; }
  }
  printf("C 0110: with 11010010 stored %ld, with 10000010 %ld; C 01101: %ld\n", cw[0], cw[1], cr);
  printf("D 10010: %ld; with 11010010 stored %ld, with 10000010 %ld\nsources %ld\n", dr, dw[0], dw[1], found);
}
