/* zsnap: tape snapshots at sweep ends, for tools/zonelaw/zonelaw.py.

   usage: gcc -O2 -o zsnap tools/zonelaw/zsnap.c && ./zsnap MACHINE STEPS [KEEP] [MAXW] [GAP]

   A right event happens when the head makes a new rightmost cell after the tape last grew on the left, or after
   the head has been at least GAP (default 20) cells left of the right end since the previous right event (so one
   event per visit, not one per new cell).  Left events
   are the mirror image.  The program keeps the last KEEP (default 200) events of each side whose tape width is at most
   MAXW (default 40000) and prints them in time order, one per line:
       side step state width tape
   where side is R or L, state is the state letter after the step, and tape is the cells from the leftmost to the
   rightmost visited cell (0/1).  On halt it prints "HALT step" and stops. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1 << 25)
static unsigned char tape[W];
typedef struct { char side; long long step; int st; int w; char *s; } Ev;
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: zsnap MACHINE STEPS [KEEP] [MAXW]\n"); return 2; }
  const char *M = argv[1]; long long T = (long long)atof(argv[2]);
  int KEEP = argc > 3 ? atoi(argv[3]) : 200; int MAXW = argc > 4 ? atoi(argv[4]) : 40000;
  long long G = argc > 5 ? atoll(argv[5]) : 20;
  int ns = (int)(strlen(M) + 1) / 7, wr[8][2], dr[8][2], nx[8][2];
  for (int s = 0; s < ns; s++) for (int r = 0; r < 2; r++) {
    const char *x = M + 7 * s + 3 * r;
    if (x[2] == '-' || x[2] == 'Z' || x[2] == 'H') nx[s][r] = -1;
    else { wr[s][r] = x[0] - '0'; dr[s][r] = x[1] == 'R' ? 1 : -1; nx[s][r] = x[2] - 'A'; }
  }
  Ev *ring[2]; int head[2] = {0, 0}, count[2] = {0, 0};
  ring[0] = calloc(KEEP, sizeof(Ev)); ring[1] = calloc(KEEP, sizeof(Ev));
  long long p = W / 2, lo = p, hi = p; int st = 0;
  int armR = 1, armL = 1;
  long long k;
  for (k = 0; k < T; k++) {
    int b = tape[p];
    if (nx[st][b] < 0) { printf("HALT %lld\n", k + 1); return 0; }
    tape[p] = wr[st][b]; p += dr[st][b]; st = nx[st][b];
    if (p <= 0 || p >= W - 1) { fprintf(stderr, "tape edge at step %lld\n", k); break; }
    int ev = -1;
    if (p > hi) { hi = p; armL = 1; if (armR) { ev = 0; armR = 0; } }
    else if (p < lo) { lo = p; armR = 1; if (armL) { ev = 1; armL = 0; } }
    long long wid = hi - lo + 1;
    if (!armR && hi - p >= G) armR = 1;
    if (!armL && p - lo >= G) armL = 1;
    if (ev >= 0 && wid <= MAXW) {
      Ev *e = &ring[ev][head[ev]];
      free(e->s); e->s = malloc(wid + 1);
      for (long long i = 0; i < wid; i++) e->s[i] = '0' + tape[lo + i];
      e->s[wid] = 0; e->side = ev ? 'L' : 'R'; e->step = k + 1; e->st = st; e->w = (int)wid;
      head[ev] = (head[ev] + 1) % KEEP; if (count[ev] < KEEP) count[ev]++;
    }
  }
  /* merge both rings in time order */
  int i0 = (head[0] - count[0] + KEEP) % KEEP, i1 = (head[1] - count[1] + KEEP) % KEEP, c0 = 0, c1 = 0;
  while (c0 < count[0] || c1 < count[1]) {
    Ev *e;
    if (c1 >= count[1] || (c0 < count[0] && ring[0][(i0 + c0) % KEEP].step < ring[1][(i1 + c1) % KEEP].step))
      e = &ring[0][(i0 + c0++) % KEEP];
    else e = &ring[1][(i1 + c1++) % KEEP];
    printf("%c %lld %c %d %s\n", e->side, e->step, 'A' + e->st, e->w, e->s);
  }
  printf("END %lld\n", k);
  return 0;
}
