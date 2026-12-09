/* raysim: the ray-among-walls model, an exact accelerated simulator, for
 *   1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD  and  1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF
 * (the same file sits in both folders).  It is the raysim of 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC (M, decoded
 * 9 December 2026), run on M's state names: 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF is M's table with the states
 * renamed (its A..F are M's F,A,B,C,D,E), so it is M started in M's state F; 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD
 * with C and D swapped is M with B0 = 1RD instead of 1LC.  The program renames the table it is given to M's names
 * and starts in the right state; every state letter it prints is M's name (D = the state that extends the tape on
 * the left: C of 1RB1LC_..., E of 1RB0RD_...).
 *
 * The model.  Away from "walls" (two equal adjacent cells) the tape alternates 1010...  A head moving right in the
 * states E,F,C crosses an alternating stretch in the cycle E@1 -> E@0 -> F@1 -> C@0 -> E@1 (period 4), a head moving
 * left in D@0 -> C@1 -> D@0 (period 2); both complement every cell they cross.  So the head is a ray that flies
 * from wall to wall: the flight complements the stretch, and its state on arrival depends only on the stretch's
 * length mod 4 (right) or mod 2 (left).  At a wall the machine is run step by step until it flies again.
 * Flights are O(log n) (a Fenwick tree of range complements and a set of wall positions), so a sweep costs a few
 * wall events instead of its length.  Exact: every machine step is counted, every halting transition is checked
 * in the single steps (a flight never reads B).
 *
 *   raysim TM STEPS [snap]       snap = 0: summary only; 1: print the tape at every new left cell reached in D
 *                                ("step D lo cells", as c/leftsnaps.c); k > 1: every k-th such snapshot
 *   raysim TM STEPS 0 sweeps     also print, every 2^j sweeps, the walls: gap from the previous wall : the wall's cells
 *   raysim TM STEPS 0 stats      count the reflections of C on a 1 by the distance to the next 00 ahead, per octave of sweeps
 *   (SIGTERM or SIGINT stops the run early and still prints the END line with the step reached)
 *   raysim TM STEPS 0 depth      for every sweep: its number, how far right of the left end it went, first 24 walls
 * Build: g++ -O2 -o raysim raysim.cpp        Trust level: trusted computation (our C++), checked against direct
 * simulation by py/check_raysim.py.
 */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <set>
#include <vector>
#include <string>
#include <csignal>

static volatile sig_atomic_t stop_now = 0;   // SIGTERM/SIGINT: stop and print the END summary line
static void on_signal(int) { stop_now = 1; }

static const char *M1 = "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD", *M1M = "1RB1LD_1RD---_1RE0LD_1LC1LD_1RF0RE_1RA0RC";
static const char *M2 = "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF", *M2M = "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC";
static const char *TM;   // the table in M's state names
static int START;        // M's name of the start state
enum { A, B, C, D, E, F };
static int W[6][2], MV[6][2], NX[6][2];

static long N;                  // tape cells (positions 0..N-1), start in the middle
static std::vector<uint8_t> fen; // Fenwick tree of XOR over the difference array of complements
static std::set<long> walls;    // j such that cell j == cell j+1, for lo <= j, j+1 <= hi
static long lo, hi;             // visited range

static inline void fen_toggle(long i) { for (i++; i <= N; i += i & -i) fen[i] ^= 1; }
static inline int val(long i) { int x = 0; for (i++; i > 0; i -= i & -i) x ^= fen[i]; return x; } // base tape is 0
static inline void flip(long a, long b) { fen_toggle(a); if (b + 1 < N) fen_toggle(b + 1); }
static inline void setwall(long j) {
  if (j < lo || j + 1 > hi) return;
  if (val(j) == val(j + 1)) walls.insert(j); else walls.erase(j);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: raysim TM STEPS [snap] [sweeps|stats|depth]\n"); return 2; }
  if (!strcmp(argv[1], M1)) { TM = M1M; START = A; }
  else if (!strcmp(argv[1], M2)) { TM = M2M; START = F; }
  else { fprintf(stderr, "raysim: only %s and %s\n", M1, M2); return 2; }
  argc--; argv++;
  unsigned long long S = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000000ULL;
  long snap = argc > 2 ? atol(argv[2]) : 0;
  bool sweeps = argc > 3 && !strcmp(argv[3], "sweeps");
  bool depth = argc > 3 && !strcmp(argv[3], "depth");
  long maxp = 0;
  bool stats = argc > 3 && !strcmp(argv[3], "stats");
  static unsigned long long gap00[40][11], ret[40][6];
  long pending = -1; int pbin = 0; bool arrivedR = false;
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *t = TM + 7 * s + 3 * b;
    if (t[2] == '-') { NX[s][b] = -1; continue; }
    W[s][b] = t[0] - '0'; MV[s][b] = t[1] == 'R' ? 1 : -1; NX[s][b] = t[2] - 'A';
  }
  N = 1L << 28; fen.assign(N + 1, 0);
  long p = N / 2 + (N / 8); lo = hi = p; int st = START;
  unsigned long long n = 0, flights = 0, singles = 0, leftcount = 0, interiorA0 = 0, near3 = 0, pre1100 = 0;
  unsigned long long nextrep = 1;
  static const int ST4[4] = {E, E, F, C};
  signal(SIGTERM, on_signal); signal(SIGINT, on_signal);
  while (n < S && !stop_now) {
    int v = val(p);
    if (stats && p == pending && arrivedR) { ret[pbin][st]++; pending = -1; }
    if (stats && st == C && v == 1 && p + 12 < hi) {   // a reflection: how far is the next 00 ahead (0 = 1100)
      int g = 0; while (g < 10 && !(val(p + 1 + g) == 0 && val(p + 2 + g) == 0)) g++;
      int bin = 0; while ((2ULL << bin) <= leftcount + 1 && bin < 39) bin++;
      gap00[bin][g]++;
      pending = p; pbin = bin;
    }
    if (st == C && v == 1 && p + 2 < hi && val(p + 1) == 0 && val(p + 2) == 0) {   // C turns on 1 1 0 0: it leaves 1 0 0 0
      pre1100++;
      if (pre1100 <= 30) fprintf(stderr, "turn at 1100 %llu: step %llu, sweep %llu, %ld cells right of the left end\n", pre1100, n, leftcount, p - lo);
    }
    // try a flight
    if (MV[st][v] == 1 && NX[st][v] >= 0 && ((st == E) || (st == F && v == 1) || (st == C && v == 0))) {
      auto it = walls.lower_bound(p);
      long end = (it == walls.end()) ? hi - 1 : std::min(*it, hi - 1);
      long k = end - p + 1;
      if (k >= 2 && n + k <= S) {
        int idx = st == E ? (v ? 0 : 1) : st == F ? 2 : 3;
        idx = (idx + k) % 4;
        if (stats && pending >= p && pending <= end) {
          int i2 = ((st == E ? (v ? 0 : 1) : st == F ? 2 : 3) + (pending - p)) % 4;
          ret[pbin][ST4[i2]]++; pending = -1;
        }
        flip(p, end); setwall(p - 1); setwall(end);
        p = end + 1; st = ST4[idx]; n += k; flights++; arrivedR = true;
        if (p > maxp) maxp = p;
        continue;
      }
    }
    if (((st == D && v == 0) || (st == C && v == 1))) {
      auto it = walls.lower_bound(p);  // largest wall j < p
      long j;
      if (it == walls.begin()) j = lo; else { --it; j = std::max(*it, lo); }
      long k = p - j;
      if (k >= 2 && n + k <= S) {   // land on a visited cell; new cells are single steps
        int idx = (st == D ? 0 : 1);
        idx = (idx + k) % 2;
        flip(j + 1, p); setwall(j); setwall(p);
        p = j; st = idx ? C : D; n += k; flights++; arrivedR = false;
        continue;
      }
    }
    // single step
    if (NX[st][v] < 0) { printf("HALT at step %llu (state %c reading %d, position %ld)\n", n, 'A' + st, v, p - N / 2 - N / 8); return 0; }
    if (st == A && v == 0 && p < hi) interiorA0++;
    if (st == F && v == 0 && p < hi && val(p - 2) == 1) {   // F reads the third 0 of a run 000: met in the safe phase
      near3++;
      if (near3 <= 30) fprintf(stderr, "near miss %llu: 000 met in the safe phase at step %llu, sweep %llu, %ld cells right of the left end\n", near3, n, leftcount, p - lo);
    }
    if (W[st][v] != v) { flip(p, p); setwall(p - 1); setwall(p); }
    arrivedR = MV[st][v] == 1;
    p += MV[st][v]; st = NX[st][v]; n++; singles++;
    if (p > maxp) maxp = p;
    if (p > hi) { hi = p; setwall(hi - 1); }
    if (p < lo) {
      lo = p; setwall(lo);
      if (st == D) {
        leftcount++;
        if (snap && (leftcount - 1) % snap == 0) {
          printf("%llu D %ld ", n, lo - N / 2 - N / 8);
          std::string s; s.reserve(hi - lo + 1);
          for (long q = lo; q <= hi; q++) s.push_back('0' + val(q));
          puts(s.c_str());
        }
        if (depth) {
          printf("%llu %ld", leftcount, maxp - lo);
          int c = 0; for (long w : walls) { if (c++ >= 24) break; printf(" %ld", w - lo); }
          printf("\n"); maxp = 0;
        }
        if (sweeps && leftcount == nextrep) {
          nextrep *= 2;
          printf("sweep %llu step %llu lo %ld hi %ld walls %zu:", leftcount, n, lo - N / 2 - N / 8, hi - N / 2 - N / 8, walls.size());
          long prev = lo - 1;
          for (long w : walls) { printf(" %ld:%c", w - prev, val(w) ? '1' : '0'); prev = w; }
          printf(" | %ld\n", hi - prev);
          fflush(stdout);
        }
      }
      if (lo < 64) { printf("tape full at step %llu\n", n); return 1; }
    }
    if (hi > N - 64) { printf("tape full at step %llu\n", n); return 1; }
  }
  if (stats) for (int b = 0; b < 40; b++) {
    unsigned long long t = 0; for (int g = 0; g <= 10; g++) t += gap00[b][g];
    if (!t) continue;
    printf("sweeps [2^%d, 2^%d): reflections of C on 1 by the distance to the next 00 (0..9, >9):", b, b + 1);
    for (int g = 0; g <= 10; g++) printf(" %llu", gap00[b][g]);
    printf("\n   the next rightward ray reaches that cell in A,B,C,D,E,F:");
    for (int q = 0; q < 6; q++) printf(" %llu", ret[b][q]);
    printf("\n");
  }
  printf("END steps %llu sweeps %llu lo %ld hi %ld walls %zu flights %llu singles %llu interiorA0 %llu near3 %llu pre1100 %llu state %c pos %ld\n",
         n, leftcount, lo - N / 2 - N / 8, hi - N / 2 - N / 8, walls.size(), flights, singles, interiorA0, near3, pre1100, 'A' + st, p - N / 2 - N / 8);
  return 0;
}
