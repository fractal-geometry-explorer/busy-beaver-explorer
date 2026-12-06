/* cyclemap: the zone of 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA as a map on its upper part U, one cycle at a time.
 *
 * A cycle start is a right record at which the tape is (lean/Rules.lean, `cycle`)
 *
 *     0^inf U LOW 1 1 (0110110111)^m 0 1 1 0 1 1 0 1 1 B> 0^inf
 *
 * where LOW is the 68-cell low digit of py/rules.py.  The program runs the real machine from such a tape (with m = 2:
 * the body's length does not matter, Lean's `trip` and `cycle`) for seven right records, the seven round trips of a
 * cycle, and expects the same form again, with U' in place of U and one word more in the body.  F(U) = U' is the
 * cycle map.  The first seven trips' cells are proved (`cycle`) for every U; the seventh trip, the carry, is not.
 *
 *   cyclemap map                 read U strings (one per line) on stdin; print for each
 *                                  OK <burst> <steps> <depth> <U'>   burst: cells added on the left (0, 30, 60, ...),
 *                                                                    depth: how far left of U's right end the head went
 *                                  HALT <steps> <pos> <state>         the machine halted
 *                                  BAD <reason> ...                   no cycle start after seven right records
 *   cyclemap iter N [EVERY]      find the first cycle start of the run from blank tape (printed as "START <record> <steps> U"),
 *                                then apply the map N times; print per cycle "<i> <burst> <len U'> <depth> <last 120 cells of U'>"
 *                                and, every EVERY cycles (default 0: never), the whole U' as "U <i> <U'>".
 *
 * Checked: iterated from the first cycle start, the map gives exactly the upper zones that c/zonemodel.c (TRIPS=1)
 * finds at its cycle starts up to right record 200,000 (all 26,443 of them, in order).
 * Build: gcc -O3 -o cyclemap cyclemap.c        Trust level: trusted computation (our C), not a proof.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *TM = "1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA";
static const char *LOW = "01100101110110110010011011100110110110010010010011001001001101101101";
static const char *WD = "0110110111", *TL = "011011011";
static int W[6][2], D[6][2], NX[6][2];
#define SZ 400000
static unsigned char tape[SZ];
static char suf[8192];

/* One cycle from U (length L).  Returns 0 OK (out = U'), 1 HALT, 2 BAD; fills burst, steps, depth. */
static int cycle(const char *U, int L, char *out, long *burst, long *steps, long *depth, char *why) {
  memset(tape, 0, SZ);
  int base = SZ / 2, k = base;
  for (int i = 0; i < L; i++) tape[k++] = U[i] - '0';
  for (const char *c = LOW; *c; c++) tape[k++] = *c - '0';
  tape[k++] = 1; tape[k++] = 1;
  for (int w = 0; w < 2; w++) for (const char *c = WD; *c; c++) tape[k++] = *c - '0';
  for (const char *c = TL; *c; c++) tape[k++] = *c - '0';
  long p = k, lo = base, hi = k, mn = p; int st = 1, rec = 0; *steps = 0;
  while (rec < 7) {
    int b = tape[p];
    if (NX[st][b] < 0) { sprintf(why, "%ld %ld %c", *steps, p - base, 'A' + st); return 1; }
    tape[p] = W[st][b]; p += D[st][b]; st = NX[st][b]; (*steps)++;
    if (p < mn) mn = p;
    if (p < lo) { lo = p; if (lo < 16) { strcpy(why, "overflow"); return 2; } }
    if (p > hi) { hi = p; rec++; }
    if (*steps > 2000000000L) { strcpy(why, "timeout"); return 2; }
  }
  strcpy(suf, LOW); strcat(suf, "11"); for (int w = 0; w < 3; w++) strcat(suf, WD); strcat(suf, TL);
  long sl = strlen(suf), start = hi - sl;
  int ok = st == 1 && start >= lo;
  for (long i = 0; i < sl && ok; i++) if (tape[start + i] != suf[i] - '0') ok = 0;
  if (!ok) { strcpy(why, "shape"); return 2; }
  int n = 0; for (long q = lo; q < start; q++) out[n++] = '0' + tape[q]; out[n] = 0;
  *burst = base - lo; *depth = (long)(base + L) - mn;
  return 0;
}

/* Run from blank tape to the first right record that is a cycle start; copy its U. */
static long first_start(char *out, long *steps_out) {
  static unsigned char t[1 << 20]; memset(t, 0, sizeof t);
  long p = 1 << 19, lo = p, hi = p, nr = 0, steps = 0; int st = 0;
  long ll = strlen(LOW);
  for (;;) {
    int b = t[p]; if (NX[st][b] < 0) return -1;
    t[p] = W[st][b]; p += D[st][b]; st = NX[st][b]; steps++;
    if (p < lo) lo = p;
    if (p <= hi) continue;
    hi = p; nr++;
    if (st != 1) continue;
    long q = hi - 9; int ok = 1;
    for (int i = 0; i < 9; i++) if (t[q + i] != TL[i] - '0') ok = 0;
    if (!ok) continue;
    int m = 0;
    while (q - 10 >= lo) { int w = 1; for (int i = 0; i < 10; i++) if (t[q - 10 + i] != WD[i] - '0') w = 0; if (!w) break; q -= 10; m++; }
    /* LOW 11 ends with a copy of WD: give one word back */
    if (m < 2) continue;
    q += 10;
    if (q - 2 - ll < lo || t[q - 1] != 1 || t[q - 2] != 1) continue;
    for (long i = 0; i < ll && ok; i++) if (t[q - 2 - ll + i] != LOW[i] - '0') ok = 0;
    if (!ok) continue;
    int n = 0; for (long x = lo; x < q - 2 - ll; x++) out[n++] = '0' + t[x]; out[n] = 0;
    *steps_out = steps; return nr;
  }
}

int main(int argc, char **argv) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *t = TM + 7 * s + 3 * b;
    if (t[2] == '-') { NX[s][b] = -1; continue; }
    W[s][b] = t[0] - '0'; D[s][b] = t[1] == 'R' ? 1 : -1; NX[s][b] = t[2] - 'A';
  }
  static char U[SZ], V[SZ], why[256];
  long burst, steps, depth;
  if (argc >= 2 && !strcmp(argv[1], "map")) {
    while (fgets(U, sizeof U, stdin)) {
      int L = strcspn(U, "\r\n"); U[L] = 0;
      int r = cycle(U, L, V, &burst, &steps, &depth, why);
      if (r == 0) printf("OK %ld %ld %ld %s\n", burst, steps, depth, V);
      else printf("%s %s\n", r == 1 ? "HALT" : "BAD", why);
      fflush(stdout);
    }
    return 0;
  }
  if (argc >= 3 && !strcmp(argv[1], "iter")) {
    long N = atol(argv[2]), EV = argc > 3 ? atol(argv[3]) : 0, st0;
    long r0 = first_start(U, &st0);
    if (r0 < 0) { printf("HALT before the first cycle start\n"); return 1; }
    printf("START %ld %ld %s\n", r0, st0, U);
    for (long i = 1; i <= N; i++) {
      int L = strlen(U);
      int r = cycle(U, L, V, &burst, &steps, &depth, why);
      if (r) { printf("%s at cycle %ld: %s\n", r == 1 ? "HALT" : "BAD", i, why); return 2; }
      int n = strlen(V);
      printf("%ld %ld %d %ld %s\n", i, burst, n, depth, n > 120 ? V + n - 120 : V);
      if (EV && i % EV == 0) printf("U %ld %s\n", i, V);
      strcpy(U, V);
    }
    return 0;
  }
  fprintf(stderr, "usage: cyclemap map < U-lines  |  cyclemap iter N [EVERY]\n");
  return 2;
}
