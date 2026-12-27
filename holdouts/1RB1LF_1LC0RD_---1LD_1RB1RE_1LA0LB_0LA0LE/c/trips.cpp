// Exact simulator for this table (both starts): 6-cell blocks, run-length coded, with jumps over repeating trips.
//
//   trips check STEPS                          every visit to the right blank occurs, in order, in the plain machine
//   trips random SEED TAPES                    random small tapes: same halts as the plain machine (2*10^6 steps)?
//   trips run SIZE                             from blank tape until the tape has 10^SIZE cells (SIZE up to 36)
//   trips rate SEED SECONDS                    late halts on the machine's own tapes with the big counts drawn again
//   trips settle SEED SECONDS                  random small tapes: at which tape length do they halt?
//
// Before the mode give the table and `n`, or `m` to mirror it so that the big block is at the right end:
//   ./trips 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE n rate 1 60
//   ./trips 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA m rate 1 60
//
// Why a jump is exact.  The run is cut into sections.  A section's path (blocks read, turns, and which counts became zero) is
// logged with the value of every count tested for zero.  Along a fixed path all counts are linear in the counts at its start.  If
// the last P sections have the same path as the P before, and the counts at the three ends form an arithmetic progression, the
// next P sections change the counts by the same amounts for as long as no tested count reaches zero earlier than logged.
//
// g++ -O3 -march=native -o trips trips.cpp
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using std::vector;
typedef __int128 Count;
typedef uint64_t u64;
static const int W = 6;

static int write_[12], right_[12], next_[12];
struct Block { uint8_t kind, q, sym, side; };            // kind 0: leaves the block, 1: halts in it, 2: never leaves it
static Block table[6][2][1 << W];                        // state, moving right?, block (leftmost cell = highest bit)

static void parse(const char *m, bool mirror) {
  for (int i = 0; i < 12; i++) {
    const char *r = m + i / 2 * 7 + i % 2 * 3;
    write_[i] = r[0] == '1'; right_[i] = (r[1] == 'R') ^ mirror; next_[i] = r[2] == '-' ? -1 : r[2] - 'A';
  }
  for (int q0 = 0; q0 < 6; q0++) for (int d = 0; d < 2; d++) for (int s = 0; s < 1 << W; s++) {
    int c[W], p = d ? 0 : W - 1, q = q0; Block b{2, 0, 0, 0};
    for (int i = 0; i < W; i++) c[i] = s >> (W - 1 - i) & 1;
    for (int k = 0; k <= 6 * W * (1 << W); k++) {
      int e = 2 * q + c[p];
      if (next_[e] < 0) { b.kind = 1; break; }
      c[p] = write_[e]; p += right_[e] ? 1 : -1; q = next_[e];
      if (p < 0 || p >= W) {
        int out = 0; for (int i = 0; i < W; i++) out = 2 * out + c[i];
        b = {0, (uint8_t)q, (uint8_t)out, (uint8_t)(p >= W)}; break;
      }
    }
    table[q0][d][s] = b;
  }
}

struct Run { int s; Count n; };
struct Section { vector<Run> tape[2]; vector<std::pair<Count, bool>> tests; u64 path; int q, d; };
enum { RUNNING, HALT, LOOP, CUT };

struct Sim {
  vector<Run> tape[2];                                   // left and right of the head, nearest run last
  int q = 0, d = 1, end = RUNNING;                       // d = 1: moving right
  u64 ops = 0, jumps = 0, max_ops = ~0ULL;
  static const int RING = 128, MAX_PERIOD = 40, LONG = 400;
  vector<Section> ring; long n = 0; u64 path = 0; vector<std::pair<Count, bool>> tests; bool inner = false; int since = 0;
  Sim() : ring(RING) {}

  void forget() { n = 0; path = 0; tests.clear(); }
  void note(u64 x) { path = (path ^ x) * 0x9E3779B97F4A7C15ULL; path ^= path >> 29; }
  void push(int side, int s, Count c) {
    auto &t = tape[side];
    if (t.empty()) { if (s) t.push_back({s, c}); return; }
    if (t.back().s == s) { t.back().n += c; path = path * 31 + 1; } else t.push_back({s, c});
  }
  void step() {
    ops++;
    auto &t = tape[d];
    if (t.empty()) {
      const Block &b = table[q][d][0];
      if (b.kind) { end = b.kind; return; }
      note(q * 2 + d + 77);
      if (b.side == d) { if (b.q == q && !b.sym) { end = LOOP; return; } push(!d, b.sym, 1); } else { push(d, b.sym, 1); d = !d; }
      q = b.q; return;
    }
    int s = t.back().s; const Block &b = table[q][d][s];
    note(q * 128 + d * 64 + s + 1000);
    if (b.kind) { end = b.kind; return; }
    if (b.side == d && b.q == q) { Count c = t.back().n; t.pop_back(); push(!d, b.sym, c); return; }  // the whole run
    Count left = t.back().n -= 1;
    tests.push_back({left, left == 0}); path = 2 * path + (left == 0);
    if (left == 0) t.pop_back();
    if (b.side == d) push(!d, b.sym, 1); else { push(d, b.sym, 1); d = !d; }
    q = b.q;
  }
  // run to the next visit to the blank beyond the right end; a long trip is cut into sections at its left turns
  void trip() {
    while (!end) {
      int before = d;
      step();
      if (end) return;
      if (ops > max_ops) { end = CUT; return; }
      if (d == 1 && tape[1].empty()) { if (inner) { inner = false; forget(); } since = 0; section(); return; }
      if (++since > LONG && !inner) { inner = true; forget(); continue; }
      if (inner && before == 1 && d == 0) section();
    }
  }
  static bool steady(const vector<Run> &a, const vector<Run> &b, const vector<Run> &c) {
    if (a.size() != b.size() || b.size() != c.size()) return false;
    for (size_t i = 0; i < a.size(); i++)
      if (a[i].s != b[i].s || b[i].s != c[i].s || b[i].n - a[i].n != c[i].n - b[i].n) return false;
    return true;
  }
  void section() {
    Section &c = ring[n % RING];
    c.tape[0] = tape[0]; c.tape[1] = tape[1]; c.path = path; c.tests.swap(tests); c.q = q; c.d = d;
    tests.clear(); path = 0;
    long t = n++;
    for (int P = 1; P <= MAX_PERIOD && 2 * P <= t; P++) {
      bool same = true;
      for (int i = 0; i < P && same; i++) same = ring[(t - i) % RING].path == ring[(t - i - P) % RING].path;
      if (!same) continue;
      Section &b = ring[(t - P) % RING], &a = ring[(t - 2 * P) % RING];
      if (a.q != b.q || b.q != c.q || a.d != b.d || b.d != c.d) continue;
      if (!steady(a.tape[0], b.tape[0], c.tape[0]) || !steady(a.tape[1], b.tape[1], c.tape[1])) continue;
      Count times = -1; bool ok = true;                  // times < 0: nothing shrinks
      auto limit = [&](Count last, Count change) {
        if (change < 0) { Count k = (last - 1) / -change; if (times < 0 || k < times) times = k; }
      };
      for (int i = 0; i < P && ok; i++) {
        auto &x = ring[(t - i) % RING].tests, &y = ring[(t - i - P) % RING].tests;
        if (x.size() != y.size()) { ok = false; break; }
        for (size_t j = 0; j < x.size(); j++) {
          Count change = x[j].first - y[j].first;
          if (x[j].second) { if (change) ok = false; } else limit(x[j].first, change);
        }
      }
      if (!ok) continue;
      for (int k = 0; k < 2; k++) for (size_t i = 0; i < c.tape[k].size(); i++) limit(c.tape[k][i].n, c.tape[k][i].n - b.tape[k][i].n);
      if (times < 0) { end = LOOP; return; }
      if (times == 0) continue;
      for (int k = 0; k < 2; k++) for (size_t i = 0; i < c.tape[k].size(); i++) tape[k][i].n += times * (c.tape[k][i].n - b.tape[k][i].n);
      jumps++; forget(); return;
    }
  }
  double size() const { double x = 1; for (auto &t : tape) for (auto &r : t) x += W * (double)r.n; return log10(x); }
};

static vector<uint8_t> cells(const vector<Run> &t) {
  vector<uint8_t> out;
  for (auto &r : t) for (long i = 0; i < (long)r.n; i++) for (int b = W - 1; b >= 0; b--) out.push_back(r.s >> b & 1);
  return out;
}
static int check(long max_steps) {
  vector<uint8_t> t(1 << 22, 0); const long start = (1 << 21) / W * W; long p = start, lo = p, hi = p, steps = 0, found = 0; int q = 0;
  for (Sim s;; found++) {
    s.trip();
    vector<uint8_t> w = cells(s.tape[0]); bool match = false;
    while (!match && steps < max_steps && !s.end) {
      int e = 2 * q + t[p]; if (next_[e] < 0) break;
      t[p] = write_[e]; p += right_[e] ? 1 : -1; q = next_[e]; steps++; lo = std::min(lo, p); hi = std::max(hi, p);
      if (q != s.q || (p - start) % W || t[p] || p < hi - W) continue;
      long b = p - (long)w.size(); match = true;
      for (long i = std::min(lo, b); i <= hi && match; i++) match = t[i] == (i >= b && i < p ? w[i - b] : 0);
    }
    if (!match) { printf("%ld visits (%lu jumps) found in order in the plain run, which ended at step %ld\n", found, (unsigned long)s.jumps, steps); return 0; }
  }
}
static void random_tape(Sim &s, std::mt19937_64 &rng) {
  static const int periodic[] = {63, 42, 21, 36, 18, 9};
  for (int i = 1 + rng() % 6; i > 0; i--) {
    int sym = rng() % 2 ? periodic[rng() % 6] : rng() % 64;
    s.push(0, sym, rng() % 3 ? 1 + rng() % 12 : 1);
  }
  s.forget(); s.q = rng() % 6;
}
static void random_tapes(int seed, int count) {
  std::mt19937_64 rng(seed); int halts = 0, late = 0, missed = 0, beyond = 0;
  for (int i = 0; i < count; i++) {
    Sim s; random_tape(s, rng);
    vector<uint8_t> w = cells(s.tape[0]), t(60000, 0); long p = 30000, steps = 0; int q = s.q; bool halt = false;
    std::copy(w.begin(), w.end(), t.begin() + p - w.size());
    while (steps < 2000000 && p > 0 && p < 59999) {
      int e = 2 * q + t[p]; if (next_[e] < 0) { halt = true; break; }
      t[p] = write_[e]; p += right_[e] ? 1 : -1; q = next_[e]; steps++;
    }
    s.max_ops = 100000;
    for (int k = 0; k < 3000 && !s.end && s.size() < 4.2; k++) s.trip();
    if (halt) { halts++; late += steps > 20000; missed += s.end != HALT; } else beyond += s.end == HALT;
  }
  printf("%d tapes: the plain machine halts on %d (%d after step 20,000), %d of them missed here; %d halts beyond the plain run\n",
         count, halts, late, missed, beyond);
}
static void run(double target) {
  Sim s; clock_t t0 = clock();
  while (!s.end && s.size() < target) s.trip();
  printf("tape length 10^%.1f, end %d, %lu block steps, %lu jumps, %.3f s\n", s.size(), s.end, (unsigned long)s.ops,
         (unsigned long)s.jumps, (double)(clock() - t0) / CLOCKS_PER_SEC);
}
// The number of steps is taken as the square of the tape length; the first 4 decades after the change are left out.
static void rate(int seed, double seconds) {
  std::mt19937_64 rng(seed); vector<Sim> own;
  for (Sim s; s.size() < 10;) { s.trip(); if (s.size() > 4) { own.emplace_back(); own.back().tape[0] = s.tape[0]; own.back().q = s.q; } }
  static const char *name[] = {"largest count, same remainder mod 12", "largest count, any", "all counts from 24, same remainder"};
  long runs[3] = {}, early[3] = {}, late[3] = {}, other = 0; double decades[3] = {}; time_t t0 = time(0);
  for (long i = 0; time(0) - t0 < seconds; i++) {
    int m = i % 3; Sim s = own[rng() % own.size()]; Run *big = nullptr;
    for (auto &r : s.tape[0]) {
      if (m == 2 && r.n >= 24) r.n += 12 * (Count)(rng() % (u64)(r.n / 12));
      if (!big || r.n > big->n) big = &r;
    }
    if (m == 0) big->n += 12 * (Count)(rng() % (u64)(big->n / 12 + 2));
    if (m == 1) big->n += (Count)(rng() % (u64)(big->n + 2));
    double from = s.size(); s.max_ops = 100000000;
    while (!s.end && s.size() < 34) s.trip();
    double gone = 2 * (s.size() - from); runs[m]++; decades[m] += std::max(0.0, gone - 4);
    if (s.end == HALT) (gone > 4 ? late : early)[m]++; else other += s.end != RUNNING;
  }
  for (int m = 0; m < 3; m++) printf("%s: %ld runs, %.0f decades, %ld early halts, %ld late halts\n", name[m], runs[m], decades[m], early[m], late[m]);
  if (other) printf("%ld runs cut or looping\n", other);
}
static void settle(int seed, double seconds) {
  std::mt19937_64 rng(seed); std::map<int, long> halts; long count = 0, reach = 0, cut = 0; time_t t0 = time(0);
  for (; time(0) - t0 < seconds; count++) {
    Sim s; random_tape(s, rng); s.max_ops = 1500000;
    while (!s.end && s.size() < 20 && s.tape[0].size() < 300) s.trip();
    if (s.end == HALT) halts[(int)s.size()]++; else if (!s.end && s.size() >= 20) reach++; else cut++;
  }
  printf("%ld tapes: %ld reach 10^20 cells, %ld cut or looping; halts by tape length:", count, reach, cut);
  for (auto &h : halts) printf(" 10^%d: %ld", h.first, h.second);
  puts("");
}
int main(int argc, char **argv) {
  std::string mode = argc > 4 ? argv[3] : "";
  if (argc > 2) parse(argv[1], argv[2][0] == 'm');
  if (mode == "check") return check(atol(argv[4]));
  if (mode == "run") { run(atof(argv[4])); return 0; }
  if (mode == "random" && argc > 5) { random_tapes(atoi(argv[4]), atoi(argv[5])); return 0; }
  if (mode == "rate" && argc > 5) { rate(atoi(argv[4]), atof(argv[5])); return 0; }
  if (mode == "settle" && argc > 5) { settle(atoi(argv[4]), atof(argv[5])); return 0; }
  fprintf(stderr, "see the comment at the top\n"); return 2;
}
