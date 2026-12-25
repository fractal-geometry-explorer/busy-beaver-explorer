// The stored side as a list of gaps (lean/Gaps.lean): at every mark, the number of 0s after each 1, and where a gap of 3 sits.
// Marks: state C with 0110 (k) or 1110 (K) from the head's cell on, or with 1000 stored just before the head (P).
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// g++ -O2 -o gaps gaps.cpp && ./gaps START STEPS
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
  long steps = atof(v[2]), gap[3][8] = {{0}}, three[3][8] = {{0}}, buried = 0, marks[3] = {0}, seen = 0;
  for (long k = 0; k < steps; k++) {
    const unsigned char *p = t + h;
    int kind = -1;
    if (s == 2) kind = p[1] && p[2] && !p[3] ? p[0] : !p[-1] && !p[-2] && !p[-3] && p[-4] ? 2 : -1;
    if (kind >= 0 && ++marks[kind] % 16 == 0) {            // every 16th mark, the 40 gaps nearest to the head
      int z = 0, g = 0, g0 = 0, g1 = 0, top = 0;
      for (int j = 1; g < 40 && z < 60; j++) {
        if (!p[-j]) { z++; continue; }
        gap[kind][z > 7 ? 7 : z]++;
        if (z == 3) three[kind][g > 7 ? 7 : g]++;
        if (kind < 2 && z == 0 && g1 == 1 && g0 == 2 && (g > 3 || (g == 3 && top > 0))) buried++;
        if (!g) top = z;
        g0 = g1; g1 = z; z = 0; g++;
      }
      seen++;
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("halt after %ld steps\n", k); return 0; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h < 200 || h > N - 200) { printf("tape too short\n"); return 1; }
  }
  for (int k = 0; k < 3; k++) {
    printf("%s: gaps", k == 0 ? "k" : k == 1 ? "K" : "P");
    for (int j = 0; j < 8; j++) printf(" %d:%ld", j, gap[k][j]);
    printf("; place of a gap 3 (0 = nearest)");
    for (int j = 0; j < 8; j++) printf(" %ld", three[k][j]);
    printf("\n");
  }
  printf("%ld marks looked at; the word 11010010 stored, at k and K: %ld\n", seen, buried);
}
