/* Measurements behind holdouts/halving-cascade/README.md (trusted computation: a plain cell-by-cell simulation).

   usage: cascade MACHINE STEPS MODE
     defects  at every second extension of the left end (one line per sweep), the tape as its list of
              "defects": a defect is a doubled bit (00 or 11); each entry is the number of cells of the alternating
              stretch before it plus a letter, a for 00 and b for 11; the last entry, the tail, ends with '|'.
              Line: step state entries...
     depth    per sweep (same moments), the number of defects left of the rightmost cell the head reached in that
              sweep. Line: step depth width
     walls    counts, by state, the moments the head steps onto a run of k >= 2 zeros (ended by a 1 inside the
              visited tape) from the left (moving right, onto the run's first cell or, if it just wrote a 0, onto
              the rest of the run) and from the right (moving left, a 1 behind it); at the end one line per k
              and side.
   Tape: 2^26 cells, enough for 10^10 steps of the three machines here. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 26)
static unsigned char tape[N];
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: cascade MACHINE STEPS defects|depth|walls\n"); return 2; }
  const char *m = argv[1];
  long long steps = (long long)atof(argv[2]);
  char mode = argv[3][1] == 'e' ? (argv[3][2] == 'f' ? 'f' : 'd') : 'w';
  int wr[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      const char *p = m + s * 7 + r * 3;
      if (p[2] == '-') { nx[s][r] = -1; continue; }
      wr[s][r] = p[0] - '0'; mv[s][r] = p[1] == 'R' ? 1 : -1; nx[s][r] = p[2] - 'A';
    }
  long long pos = N / 2, lo = pos, hi = pos, mx = pos, rec = 0;
  int st = 0, prevd = 0;
  long long wl[8][6], wrc[8][6];
  memset(wl, 0, sizeof wl); memset(wrc, 0, sizeof wrc);
  for (long long t = 1; t <= steps; t++) {
    if (mode == 'w') {
      if (prevd == 1 && pos < hi) {
        int k = 0; while (k < 7 && tape[pos + k] == 0) k++;
        if (k >= 2 && k < 7 && pos + k <= hi && tape[pos + k] == 1) wl[k][st]++;
      }
      if (prevd == -1 && tape[pos + 1] == 1 && pos > lo) {
        int k = 0; while (k < 7 && tape[pos - k] == 0) k++;
        if (k >= 2 && k < 7 && pos - k >= lo && tape[pos - k] == 1) wrc[k][st]++;
      }
    }
    int r = tape[pos];
    if (nx[st][r] < 0) { printf("HALT %lld\n", t); return 1; }
    tape[pos] = wr[st][r]; prevd = mv[st][r]; pos += prevd; st = nx[st][r];
    if (pos > hi) hi = pos;
    if (pos > mx) mx = pos;
    if (pos < 1 || pos > N - 2) { printf("TAPE FULL %lld\n", t); return 1; }
    if (pos < lo) {
      lo = pos;
      if (++rec % 2) { continue; }  /* left extensions come in pairs; report the second of each pair */
      if (mode == 'f') {
        printf("%lld %c", t, 'A' + st);
        long long last = lo;
        for (long long i = lo; i < hi; i++)
          if (tape[i] == tape[i + 1]) { printf(" %lld%c", i - last, tape[i] ? 'b' : 'a'); last = i + 1; }
        printf(" %lld|\n", hi - last);
      } else if (mode == 'd') {
        int d = 0; for (long long i = lo; i < mx; i++) if (tape[i] == tape[i + 1]) d++;
        printf("%lld %d %lld\n", t, d, hi - lo + 1);
      }
      mx = pos;
    }
  }
  if (mode == 'w')
    for (int k = 2; k < 7; k++)
      for (int side = 0; side < 2; side++) {
        printf("zeros %d from %s:", k, side ? "right" : "left");
        for (int s = 0; s < 6; s++) printf(" %c=%lld", 'A' + s, side ? wrc[k][s] : wl[k][s]);
        printf("\n");
      }
  return 0;
}
