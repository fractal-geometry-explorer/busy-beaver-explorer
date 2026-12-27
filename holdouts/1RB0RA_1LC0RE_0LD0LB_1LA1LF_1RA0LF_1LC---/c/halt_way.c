// Replays data/halt_way cell by cell: gcc -O3 -o halt_way halt_way.c && ./halt_way ../data/halt_way [LONG]
// Starts from the tape of one run of 6 cells (the first trip from blank tape).  Before every trip each run of 8 or more cells
// gets a new length: 8 to 11 (by its remainder mod 4) plus LONG (default 60, a multiple of 4).  Each line "N P:E ..." names
// the runs that are short instead in trip N: P runs behind it, 8 to 11 plus E cells.  Checks the neighbour rule for them
// (left neighbour at least 5 cells, right neighbour not exactly 2) and runs the trip on a plain array of cells.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *TM = "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
#define MID 200000
static unsigned char t[2 * MID];
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r");
  long LONG = c > 2 ? atol(v[2]) : 60, next = -1, steps = 0, shorts = 0, least = 1 << 30;
  char line[400] = "";
  int r[400], n = 1, most = 1;
  int w[5][2], mv[5][2], nx[5][2];
  for (int s = 0; s < 5; s++) for (int b = 0; b < 2; b++) {
    const char *x = TM + 7 * s + 3 * b;
    w[s][b] = x[0] - '0'; mv[s][b] = x[1] == 'R' ? 1 : -1; nx[s][b] = x[2] - 'A';
  }
  r[0] = 6;
  if (fgets(line, sizeof line, f)) next = atol(line);
  for (long trip = 1;; trip++) {
    int x[400];
    for (int i = 0; i < n; i++) x[i] = r[i] >= 8 ? 8 + r[i] % 4 + LONG : r[i];
    if (trip == next) {
      char *q = strchr(line, ' ');
      while (q && *++q >= '0') {
        int p, e; sscanf(q, "%d:%d", &p, &e);
        int i = n - 1 - p;
        if (i < 1 || r[i] < 8 || r[i - 1] < 5 || (i + 1 < n && r[i + 1] == 2)) { printf("trip %ld: rule broken\n", trip); return 1; }
        x[i] = 8 + r[i] % 4 + e; shorts++;
        int l = r[i - 1] >= 8 ? 8 : r[i - 1]; if (l < least) least = l;
        q = strchr(q, ' ');
      }
      printf("trip %ld:", trip);
      for (int i = 0; i < n; i++) printf(" %d", x[i]);
      puts("");
      next = fgets(line, sizeof line, f) ? atol(line) : -1;
    }
    // cells: the first run starts with 0, two neighbouring runs meet at a doubled cell
    int lo = MID, pos = lo, b = 0;
    for (int i = 0; i < n; i++) for (int k = 0; k < x[i]; k++) { t[pos++] = b; if (k + 1 < x[i]) b ^= 1; }
    int hi = pos - 1, h = lo, s = 0;             // first and last visited cell, head, state A
    memset(t + pos, 0, 4096); memset(t + lo - 4096, 0, 4096);
    for (;;) {
      int a = t[h];
      if (s == 5) {
        if (a) { printf("HALT in trip %ld, %ld steps, at most %d runs, %ld short runs, left neighbours at least %ld%s\n", trip, steps, most, shorts, least, least == 8 ? " (8 or more)" : ""); return 0; }
        t[h] = 1; h--; s = 2;
      } else { t[h] = w[s][a]; h += mv[s][a]; s = nx[s][a]; }
      steps++;
      if (h > hi) hi = h;
      if (h < lo) { lo = h; if (s == 0) break; }
      if (hi > MID + 100000 || lo < MID - 4000) { puts("tape too long"); return 1; }
    }
    while (hi > lo && !t[hi]) hi--;              // blank cells at the end are not a run
    n = 0; r[0] = 1;
    for (int i = lo + 1; i <= hi; i++) if (t[i] == t[i - 1]) r[++n] = 1; else r[n]++;
    n++;
    if (n > most) most = n;
  }
}
