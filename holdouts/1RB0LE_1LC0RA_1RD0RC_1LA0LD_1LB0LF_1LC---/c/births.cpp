// How often the rules of lean/Walls.lean are used, and where the walls that the head meets come from.
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// Patterns are matched at the head in state C; L reads outward from the head, R inward from the head's cell.
// g++ -O2 -o births births.cpp && ./births START STEPS
#include <cstdio>
#include <cstdlib>
static const int N = 1 << 18;
static unsigned char t[N];
static unsigned char mark[N];  // 1 where the gate has left an extra 101 that the head has not gone past since
static int h = N / 2;
static bool L(const char *w) { for (int j = 1; *w; w++, j++) if (t[h - j] != *w - '0') return false; return true; }
static bool R(const char *w) { for (int j = 0; *w; w++, j++) if (t[h + j] != *w - '0') return false; return true; }
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]);
  // 0 = since the last turn near the middle the head has passed stored letters only, 1 = something else too
  int src = 1, at = 0;
  long steps = atof(v[2]), births = 0, extra[2] = {0, 0}, fresh = 0, late = 0, due = -1, walls[2][2] = {{0, 0}, {0, 0}};
  for (long k = 0; k < steps; k++) {
    if (s == 2) {
      if (L("00010010101")) {
        src = 0;
        if (R("0101100")) { births++; late += R("01011000101101") || R("0101100101100"); due = k + 107; at = h + 4; }  // the extra 101 will start at h + 4
        for (int a = 0; a < 2; a++) if (R(a ? "1010101101" : "101101100")) { extra[a]++; fresh += mark[h]; }
      } else if (R("11100100")) {
        if (L("010010")) { walls[0][src]++; src = 1; }
        else if (L("0010010")) { walls[1][src]++; src = 1; }
        else if (L("010101") || L("0010101")) {}
        else src = 1;
      }
    }
    if (k == due) mark[at] = 1;
    if (k > due) mark[h - 8] = 0;
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("HALT at %ld\n", k); return 1; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
  }
  printf("letters made at the gate %ld (%ld with a letter behind the gate); walls written from an extra 101: %ld of 010010, %ld of 0010010 (left there by the gate: %ld)\n", births, late, extra[0], extra[1], fresh);
  for (int w = 0; w < 2; w++)
    printf("wall %s met: %ld behind stored letters only, %ld otherwise\n",
           w ? "0010010" : "010010", walls[w][0], walls[w][1]);
}
