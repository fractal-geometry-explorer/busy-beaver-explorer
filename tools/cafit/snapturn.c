/* snapturn: run a two-symbol machine from blank tape and print the whole tape at each round trip of the head.
 *
 * usage: snapturn MACHINE STEPS MAXSNAPS MODE [GAP]
 *
 * MODE T (turns): a left event is armed when the head is right of the middle of the visited tape; it fires when the
 *   head, having turned at a point in the left quarter, is GAP cells (default 40) right of that turning point.  The
 *   right event is the mirror image.  So there is one left event per round trip even when the head does not reach
 *   the end of the tape every time (bells, inner walls).
 * MODE E (end visits): a left event is armed when the head is more than GAP cells from the left end and fires when
 *   it comes within 6 cells of it (the convention of holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/ca_check.py).
 *
 * Output, one line per event:  L|R step lo hi head state far turn tape
 *   lo, hi: the visited tape (cells relative to the start cell); tape: its cells lo..hi as 0/1;
 *   far: for a left event, the rightmost cell the head reached since the previous left event (for a right event the
 *   leftmost since the previous right event), i.e. the extent of the trip that just ended;
 *   turn: the turning point (mode T) or the head position (mode E).
 * HALT step or OOB step ends the output early.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1 << 23)
static unsigned char t[W];
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: snapturn MACHINE STEPS MAXSNAPS T|E [GAP]\n"); return 1; }
  const char *tm = argv[1];
  long long N = atoll(argv[2]);
  long MS = atol(argv[3]);
  char mode = argv[4][0];
  long GAP = argc > 5 ? atol(argv[5]) : 40;
  int ns[6][2], mv[6][2], wr[6][2];
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *p = tm + s * 7 + b * 3;
      if (p[0] == '-') { ns[s][b] = -1; wr[s][b] = 0; mv[s][b] = 0; continue; }
      wr[s][b] = p[0] - '0'; mv[s][b] = p[1] == 'R' ? 1 : -1; ns[s][b] = p[2] - 'A';
    }
  long h = W / 2, lo = h, hi = h, exmax = h, exmin = h, tmin = h, tmax = h, cnt = 0;
  int st = 0, armL = 0, armR = 0;
  for (long long i = 0; i < N; i++) {
    int b = t[h], n = ns[st][b];
    if (n < 0) { printf("HALT %lld\n", i + 1); return 0; }
    t[h] = wr[st][b]; h += mv[st][b]; st = n;
    if (h < 2 || h > W - 3) { printf("OOB %lld\n", i + 1); return 0; }
    if (h < lo) lo = h;
    if (h > hi) hi = h;
    if (h > exmax) exmax = h;
    if (h < exmin) exmin = h;
    int ev = 0; long turn = h;
    if (mode == 'T') {
      if (!armL && h > lo + (hi - lo) / 2) { armL = 1; tmin = h; }
      if (!armR && h < hi - (hi - lo) / 2) { armR = 1; tmax = h; }
      if (armL) { if (h < tmin) tmin = h; if (h >= tmin + GAP && tmin < lo + (hi - lo) / 4) { ev = -1; armL = 0; turn = tmin; } }
      if (!ev && armR) { if (h > tmax) tmax = h; if (h <= tmax - GAP && tmax > hi - (hi - lo) / 4) { ev = 1; armR = 0; turn = tmax; } }
    } else {
      if (h - lo > GAP) armL = 1;
      if (hi - h > GAP) armR = 1;
      if (armL && h <= lo + 6) { ev = -1; armL = 0; }
      else if (armR && h >= hi - 6) { ev = 1; armR = 0; }
    }
    if (ev) {
      printf("%c %lld %ld %ld %ld %c %ld %ld ", ev < 0 ? 'L' : 'R', i + 1, lo - W / 2, hi - W / 2, h - W / 2, 'A' + st,
             (ev < 0 ? exmax : exmin) - W / 2, turn - W / 2);
      if (ev < 0) exmax = h; else exmin = h;
      for (long x = lo; x <= hi; x++) putchar('0' + t[x]);
      putchar('\n');
      if (++cnt >= MS) return 0;
    }
  }
  return 0;
}
