/* raysim_lr: raysim.cpp (unchanged model) with checkpoints for tools/longrun (the 10^17-step halt hunt).
 *   raysim_lr STEPS            resumes from $LR_CKPT/state.bin if present; checkpoints state.bin + results.txt + COMMIT
 *                              every 5 minutes (and on SIGTERM); the tape is stored as (lo, hi, cell lo, wall list).
 *   raysim_lr --check DIR      verify a checkpoint (walls sorted and inside [lo, hi], header sane)
 * Original description of raysim follows.
 *
 * raysim: the ray-among-walls model of 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC, an exact accelerated simulator.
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
 *   raysim STEPS [snap]        snap = 0: summary only; 1: print the tape at every new left cell reached in D
 *                              ("step D lo cells", as c/leftsnaps.c); k > 1: every k-th such snapshot
 *   raysim STEPS 0 sweeps      also print, every 2^j sweeps, the walls: gap from the previous wall : the wall's cells
 *   raysim STEPS 0 stats       count the reflections of C on a 1 by the distance to the next 00 ahead, per octave of sweeps
 *   raysim STEPS 0 depth       for every sweep: its number, how far right of the left end it went, first 24 walls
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
#include <ctime>
#include <unistd.h>
static volatile sig_atomic_t gotterm = 0;
static void onterm(int) { gotterm = 1; }
static std::string LOG;  // near misses and sweep reports, kept in the checkpoint
static void logf_(const char *fmt, ...) __attribute__((format(printf,1,2)));
#include <cstdarg>
static void logf_(const char *fmt, ...) { char b[4096]; va_list ap; va_start(ap, fmt); vsnprintf(b, sizeof b, fmt, ap); va_end(ap); LOG += b; fputs(b, stderr); }

static const char *TM = "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC";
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
  unsigned long long S = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000000ULL;
  long snap = argc > 2 ? atol(argv[2]) : 0;
  bool sweeps = true;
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
  N = 1L << 30; fen.assign(N + 1, 0);
  long p = N / 2 + (N / 8); lo = hi = p; int st = A;
  unsigned long long n = 0, flights = 0, singles = 0, leftcount = 0, interiorA0 = 0, near3 = 0, pre1100 = 0;
  unsigned long long nextrep = 1;
  static const int ST4[4] = {E, E, F, C};
  const char *ck = getenv("LR_CKPT"); std::string CK = ck ? ck : ".";
  // ---- resume
  { FILE *f = fopen((CK + "/state.bin").c_str(), "rb");
    if (f) {
      long hdr[16]; unsigned long long u[12]; size_t nw;
      if (fread(hdr, sizeof hdr, 1, f) != 1 || fread(u, sizeof u, 1, f) != 1 || fread(&nw, sizeof nw, 1, f) != 1) { fprintf(stderr, "bad state\n"); return 2; }
      if (hdr[0] != N) { fprintf(stderr, "N mismatch\n"); return 2; }
      p = hdr[1]; st = (int)hdr[2]; lo = hdr[3]; hi = hdr[4]; int v0 = (int)hdr[5]; maxp = hdr[6];
      n = u[0]; flights = u[1]; singles = u[2]; leftcount = u[3]; interiorA0 = u[4]; near3 = u[5]; pre1100 = u[6]; nextrep = u[7];
      std::vector<long> wl(nw); if (nw && fread(wl.data(), sizeof(long), nw, f) != nw) { fprintf(stderr, "bad walls\n"); return 2; }
      fclose(f);
      // cells lo..hi: alternate, except equal across each wall j (cells j, j+1); outside [lo,hi] the base 0
      std::vector<uint8_t> d(N + 2, 0);  // difference array: d[i] = cell(i) ^ cell(i-1)
      size_t wi = 0; int prev = 0, cur = v0;
      for (long q = lo; q <= hi; q++) {
        if (q > lo) { if (wi < nw && wl[wi] == q - 1) { wi++; } else cur ^= 1; }
        d[q] = cur ^ prev; prev = cur;
      }
      d[hi + 1] = prev;  // back to 0
      // O(N) Fenwick build over XOR: fen[i] (1-based) covers d[i-1 - lowbit + 1 .. i-1]
      for (long i = 1; i <= N; i++) { fen[i] ^= d[i - 1]; long j = i + (i & -i); if (j <= N) fen[j] ^= fen[i]; }
      walls.clear(); for (long w : wl) walls.insert(w);
      FILE *g = fopen((CK + "/results.txt").c_str(), "rb");
      if (g) { char b[65536]; size_t r; while ((r = fread(b, 1, sizeof b, g)) > 0) LOG.append(b, r); fclose(g); }
      fprintf(stderr, "resumed at step %llu sweep %llu walls %zu\n", n, leftcount, walls.size());
      // self-check: walls recomputed from the Fenwick tree must equal the stored list
      long bad = 0; for (long q = lo; q < hi; q++) { bool w = val(q) == val(q + 1); if (w != (walls.count(q) > 0)) bad++; if (q - lo > 2000000) break; }
      if (bad || val(lo) != v0) { fprintf(stderr, "resume self-check failed (%ld)\n", bad); return 2; }
    } }
  auto save = [&](const char *why) {
    std::string tmp = CK + "/state.bin.tmp";
    FILE *f = fopen(tmp.c_str(), "wb");
    long hdr[16] = {N, p, st, lo, hi, val(lo), maxp};
    unsigned long long u[12] = {n, flights, singles, leftcount, interiorA0, near3, pre1100, nextrep};
    size_t nw = walls.size(); std::vector<long> wl(walls.begin(), walls.end());
    fwrite(hdr, sizeof hdr, 1, f); fwrite(u, sizeof u, 1, f); fwrite(&nw, sizeof nw, 1, f); if (nw) fwrite(wl.data(), sizeof(long), nw, f);
    fflush(f); fsync(fileno(f)); fclose(f); rename(tmp.c_str(), (CK + "/state.bin").c_str());
    std::string head; char b[1024];
    snprintf(b, sizeof b, "%s: steps %llu sweeps %llu lo %ld hi %ld walls %zu flights %llu singles %llu interiorA0 %llu near3 %llu pre1100 %llu state %c\n",
             why, n, leftcount, lo - N / 2 - N / 8, hi - N / 2 - N / 8, walls.size(), flights, singles, interiorA0, near3, pre1100, 'A' + st);
    std::string all = LOG + "STATUS " + b;
    tmp = CK + "/results.txt.tmp"; f = fopen(tmp.c_str(), "wb"); fwrite(all.data(), 1, all.size(), f); fflush(f); fsync(fileno(f)); fclose(f);
    rename(tmp.c_str(), (CK + "/results.txt").c_str());
    // LOG must not contain the STATUS line (it is regenerated each time)
    tmp = CK + "/PROGRESS.tmp"; f = fopen(tmp.c_str(), "wb"); fprintf(f, "%.3e steps, sweep %llu, walls %zu, pre1100 %llu, near3 %llu", (double)n, leftcount, walls.size(), pre1100, near3); fclose(f);
    rename(tmp.c_str(), (CK + "/PROGRESS").c_str());
    tmp = CK + "/COMMIT.tmp"; f = fopen(tmp.c_str(), "wb"); fprintf(f, "%llu\n", n); fclose(f); rename(tmp.c_str(), (CK + "/COMMIT").c_str());
  };
  signal(SIGTERM, onterm);
  time_t lastck = time(0);
  unsigned long long iter = 0;
  while (n < S) {
    if ((++iter & 0xFFFFF) == 0 || gotterm) {
      if (gotterm) { save("SIGTERM"); return 3; }
      if (time(0) - lastck >= 300) { save("checkpoint"); lastck = time(0); }
    }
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
      if (pre1100 <= 30) logf_("turn at 1100 %llu: step %llu, sweep %llu, %ld cells right of the left end\n", pre1100, n, leftcount, p - lo);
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
    if (NX[st][v] < 0) { logf_("HALT at step %llu (state %c reading %d, position %ld)\n", n, 'A' + st, v, p - N / 2 - N / 8); save("HALT"); return 0; }
    if (st == A && v == 0 && p < hi) interiorA0++;
    if (st == F && v == 0 && p < hi && val(p - 2) == 1) {   // F reads the third 0 of a run 000: met in the safe phase
      near3++;
      if (near3 <= 30) logf_("near miss %llu: 000 met in the safe phase at step %llu, sweep %llu, %ld cells right of the left end\n", near3, n, leftcount, p - lo);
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
          logf_("sweep %llu step %llu lo %ld hi %ld walls %zu:", leftcount, n, lo - N / 2 - N / 8, hi - N / 2 - N / 8, walls.size());
          long prev = lo - 1;
          for (long w : walls) { logf_(" %ld:%c", w - prev, val(w) ? '1' : '0'); prev = w; }
          logf_(" | %ld\n", hi - prev);
          fflush(stdout);
        }
      }
      if (lo < 64) { logf_("tape full at step %llu\n", n); save("TAPE FULL"); return 0; }
    }
    if (hi > N - 64) { logf_("tape full at step %llu\n", n); save("TAPE FULL"); return 0; }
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
  save("DONE");
  printf("END steps %llu sweeps %llu lo %ld hi %ld walls %zu flights %llu singles %llu interiorA0 %llu near3 %llu pre1100 %llu state %c pos %ld\n",
         n, leftcount, lo - N / 2 - N / 8, hi - N / 2 - N / 8, walls.size(), flights, singles, interiorA0, near3, pre1100, 'A' + st, p - N / 2 - N / 8);
  return 0;
}
