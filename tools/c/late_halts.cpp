// Late-halt screen: does a machine keep halting at a steady rate per decade of steps when its big counts are random?
//
//   late_halts MACHINE SECONDS [SEED]
//
// The machine is run from blank tape with rleaccel.cpp (the fastest of 12 block sizes is used).  Tapes of its own run between
// 10^7 and 10^22 steps are kept, big counts in them are drawn again (same remainder mod 12), and each changed tape is run on to
// 10^65 steps.  A halt more than 4 decades after the change is "late"; `decades` leaves out those first 4.
// mode 0: the largest count up to doubled; 1: the same without keeping the remainder; 2: every count of 24 or more.
// "slow" means the accelerated run does not reach 10^35 steps in about a second, so nothing was measured.
//
// g++ -O2 -std=c++17 -o late_halts late_halts.cpp
#define main rleaccel_main
#include "rleaccel.cpp"
#undef main
#include <map>
#include <random>

static const double TARGET = 65, SETTLE = 4;
static const uint64_t MAX_MACRO = 1500000;
static double lg(const Sim &s) { return log10(s.steps.dbl() + 1); }

struct Snap { vector<Run> L, R; int q, d; double lg; };
struct Count { long trials = 0, early = 0, late = 0, nonhalt = 0, cut = 0; double decades = 0; };

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: late_halts MACHINE SECONDS [SEED]\n"); return 2; }
  parse(argv[1]);
  double seconds = atof(argv[2]);
  mt19937_64 rng(argc > 3 ? atoi(argv[3]) : 1);

  double best = 0, best_time = 1e9; int K = 0, back = 0;
  for (int k = 1; k <= 6; k++) for (int b = 0; b < 2; b++) {
    Sim s(k, b); double t = now();
    while (s.live() && s.nmacro < MAX_MACRO && lg(s) < TARGET && now() - t < 1.2) s.run(s.nmacro + 2000);
    double used = now() - t, l = min(lg(s), TARGET);
    if (l > best + 1e-9 || (l >= TARGET && used < best_time)) { best = l; best_time = used; K = k; back = b; }
  }
  if (best < 35) { printf("%s slow: 10^%.1f steps\n", argv[1], best); return 0; }

  vector<Snap> snaps;
  { Sim s(K, back); double next = 7;
    while (s.live() && lg(s) < 22 && s.nmacro < MAX_MACRO) {
      s.run(s.nmacro + 1);
      if (lg(s) >= next) { snaps.push_back({s.L, s.R, s.q, s.d, lg(s)}); next = lg(s) + 0.05; }
    } }
  if (snaps.empty()) { printf("%s no tapes kept\n", argv[1]); return 0; }

  Count count[3]; map<int, int> where; Sim s(K, back); double t0 = now();
  for (long it = 0; now() - t0 < seconds; it++) {
    int mode = it % 3; const Snap &p = snaps[rng() % snaps.size()];
    s.L = p.L; s.R = p.R; s.q = p.q; s.d = p.d; s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
    s.nmacro = 0; s.proofcost = 0; s.steps = U256::ofu((u128)pow(10, p.lg));
    Run *big = nullptr;
    for (auto *w : {&s.L, &s.R}) for (auto &r : *w) {
      if (r.cnt == INF) continue;
      if (mode == 2 && r.cnt >= 24) r.cnt += 12 * (i128)(rng() % (uint64_t)(r.cnt / 12));
      if (!big || r.cnt > big->cnt) big = &r;
    }
    if (!big) continue;
    if (mode == 0) big->cnt += 12 * (i128)(rng() % (uint64_t)(big->cnt / 12 + 2));
    if (mode == 1) big->cnt += (i128)(rng() % (uint64_t)(big->cnt + 2));
    while (s.live() && s.nmacro < MAX_MACRO && lg(s) < TARGET) s.run(s.nmacro + 500);
    double l = lg(s), gone = min(l, TARGET) - p.lg; Count &c = count[mode];
    c.trials++; c.decades += max(0.0, gone - SETTLE);
    if (s.halted) { if (gone > SETTLE) { c.late++; where[(int)l / 5 * 5]++; } else c.early++; }
    else if (s.nonhalt) c.nonhalt++;
    else if (l < TARGET - 0.01 && !s.overflow_) c.cut++;
  }
  printf("%s K %d%s", argv[1], K, back ? "b" : "");
  for (int m = 0; m < 3; m++)
    printf(" | mode %d: %ld runs, %ld early, %ld late, %ld loop, %ld cut, %.0f decades", m, count[m].trials, count[m].early,
           count[m].late, count[m].nonhalt, count[m].cut, count[m].decades);
  printf(" | late halts by log10(steps):");
  for (auto &x : where) printf(" %d:%d", x.first, x.second);
  puts("");
}
