// Which move wrote each gate 0101100 and each extra 101 that the head meets (lean/Walls.lean, lean/Gates.lean).
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// Every written cell is labelled with the last rule that was entered before the write.  A gate or a 101 gets the label
// of its cell that was written last.  L reads outward from the head, R inward from the head's cell.
// g++ -O2 -o gates gates.cpp && ./gates START STEPS
#include <cstdio>
#include <cstdlib>
static const int N = 1 << 18;
static unsigned char t[N], lab[N];
static long when[N];
static int h = N / 2;
static bool L(const char *w) { for (int j = 1; *w; w++, j++) if (t[h - j] != *w - '0') return false; return true; }
static bool R(const char *w) { for (int j = 0; *w; w++, j++) if (t[h + j] != *w - '0') return false; return true; }
static int writer(int n) { int b = h; for (int j = 1; j < n; j++) if (when[h + j] > when[b]) b = h + j; return lab[b]; }
enum { OTHER, USED, BIRTH, BEHIND, HEADER, KINDS };
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]), cur = OTHER;
  long steps = atof(v[2]), gate[KINDS] = {0}, extra[KINDS] = {0}, until = 0;
  for (long k = 1; k <= steps; k++) {
    if (s == 2 && k >= until) {
      if (L("000100")) {
        cur = OTHER;
        if (L("00010010101")) {
          if (R("0101100")) { gate[writer(7)]++; cur = BIRTH; until = k + 107; }                 // birth
          else if (R("1010101101") || R("101101100")) extra[writer(3)]++;                        // extra_wall
        } else if (L("00010010010101") && R("0101100")) { cur = BEHIND; until = k + 184; }       // gate_behind_101
      } else if (R("1110010")) {
        cur = OTHER;
        if (R("11100100") && L("101")) cur = USED;                                               // used_wall_leaves_gate
        else if (R("11100101100") && L("010101")) { cur = HEADER; until = k + 18; }              // extra_from_header
      }
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("HALT at %ld\n", k); return 1; }
    t[h] = wr[i]; lab[h] = cur; when[h] = k; h += mv[i]; s = nx[i];
  }
  long g = 0, e = 0;
  for (int i = 0; i < KINDS; i++) g += gate[i], e += extra[i];
  printf("gates used %ld: left by a used wall %ld, other %ld\n", g, gate[USED], g - gate[USED]);
  printf("extra 101 written as walls %ld: from a gate %ld, from a gate behind a 101 %ld, from the header %ld, other %ld\n",
         e, extra[BIRTH], extra[BEHIND], extra[HEADER], extra[OTHER] + extra[USED]);
}
