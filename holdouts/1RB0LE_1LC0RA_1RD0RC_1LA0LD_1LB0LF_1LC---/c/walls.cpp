// Where the head turns back on its way out to the end that carries the stored text (lean/Zone.lean, lean/Opening.lean).
// A turn is a change of direction after a trip of more than 30 cells each way.  Each outer turn is put down to
//   the end   : state C on the header 11100100 with blank tape outside (`turn`),
//   a wall    : the same header with 010010 or 0010010 outside, nearest cell first (`wall`, `wall₂`),
// if that pattern was the last one seen and the turn's outermost cell lies at most 12 cells outside it; else it is "other".
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// g++ -O2 -o walls walls.cpp && ./walls START STEPS
#include <cstdio>
#include <cstdlib>
static const int N = 1 << 18;
static unsigned char t[N];
static bool out(int h, const char *w) { for (int j = 1; *w; w++, j++) if (t[h - j] != *w - '0') return false; return true; }
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]), h = N / 2, ext = h, dir = 1, kind = 3, at = 0;
  long steps = atof(v[2]), n[4] = {0, 0, 0, 0};
  for (long k = 0; k < steps; k++) {
    if (s == 2 && t[h] && t[h + 1] && t[h + 2] && !t[h + 3] && !t[h + 4] && t[h + 5] && !t[h + 6] && !t[h + 7]) {
      int q = out(h, "0000000000") ? 0 : out(h, "010010") ? 1 : out(h, "0010010") ? 2 : 3;
      if (q < 3) kind = q, at = h;
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("HALT at %ld\n", k); return 1; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (dir > 0) {
      if (h > ext) ext = h; else if (ext - h > 30) { dir = -1; ext = h; kind = 3; }
    } else {
      if (h < ext) ext = h;
      else if (h - ext > 30) { n[kind < 3 && at - ext <= 12 && at >= ext ? kind : 3]++; dir = 1; ext = h; }
    }
  }
  printf("outer turns %ld: at the end %ld, at a wall 010010 %ld, at a wall 0010010 %ld, other %ld\n",
         n[0] + n[1] + n[2] + n[3], n[0], n[1], n[2], n[3]);
}
