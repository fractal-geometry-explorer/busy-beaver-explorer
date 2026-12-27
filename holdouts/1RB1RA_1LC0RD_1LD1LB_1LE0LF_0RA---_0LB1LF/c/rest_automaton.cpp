// Which tapes make 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF halt: a learned finite automaton, tested here by direct
// simulation.
//
// A tape at rest is a word that starts and ends in 1 (or is cut anywhere), with the head in state A on the blank cell
// right of it and nothing further right.  Cut it between equal neighbours into maximal alternating pieces; the list of
// their lengths describes the tape (a leftover 00 is the cut between two pieces of even length).  The automaton in
// data/rest_automaton.txt reads this list from left to right: line s (from 0) holds "H" or "." and the next states for
// the lengths 1..24; longer lengths are reduced by 12 until they are at most 24.  It starts in state 0.  "H" means: the
// run from this tape halts.  It was learned (Angluin's L*) from runs of 8,000 steps, so it is measured, not proved.
//
//   g++ -O2 -std=c++17 -o rest_automaton rest_automaton.cpp
//   ./rest_automaton FILE test SEED COUNT STEPS   COUNT random lists: does "H" agree with a direct run of STEPS steps?
//   ./rest_automaton FILE run STATE STEPS         the states that the lists seen along the run from blank tape started
//                                                 in state STATE (A, B, C or D) lead through
//   ./rest_automaton FILE carry SEED COUNT STEPS  from COUNT random lists that stay in the seven states of the real
//                                                 runs: how often the list at the next stop leaves them
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

// 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF: write, move, next state
static const int W[6][2] = {{1, 1}, {1, 0}, {1, 1}, {1, 0}, {0, 1}, {0, 1}};
static const int MV[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {-1, -1}, {1, 1}, {-1, -1}};
static const int NX[6][2] = {{1, 0}, {2, 3}, {3, 1}, {4, 5}, {0, -1}, {1, 5}};
static const int SEVEN[7] = {0, 1, 5, 20, 37, 38, 39};  // the only states the real runs were seen in

struct Automaton {
  vector<vector<int>> next;
  vector<bool> halts;
  explicit Automaton(const char *file) {
    ifstream f(file);
    string line;
    while (getline(f, line)) {
      istringstream is(line);
      string tag;
      is >> tag;
      halts.push_back(tag == "H");
      next.emplace_back();
      for (int x; is >> x;) next.back().push_back(x);
      if (next.back().size() != 24) { puts("bad automaton file"); exit(2); }
    }
    if (next.empty()) { puts("no automaton file"); exit(2); }
  }
  int step(int s, int n) const { while (n > 24) n -= 12; return next[s][n - 1]; }
};

struct Machine {
  vector<char> t;
  int p, s, ones_right = 0;  // ones_right: number of 1s strictly right of the head
  int lo;                    // no 1 left of this cell
  bool halted = false;
  bool step() {  // false when the tape is too short
    int x = t[p];
    if (s == 4 && x) { halted = true; return true; }
    t[p] = W[s][x];
    int m = MV[s][x];
    s = NX[s][x];
    if (m > 0) ones_right -= t[p + 1]; else ones_right += t[p];
    p += m;
    if (p < lo) lo = p;
    return p > 2 && p + 3 < (int)t.size();
  }
  // direct run to the next stop at the right end; false if the budget or the tape ends or the machine halts first
  bool next_rest(long &budget) {
    while (budget > 0) {
      budget--;
      if (!step()) { budget = 0; return false; }
      if (halted) return false;
      if (s == 0 && !t[p] && !ones_right && t[p - 1]) return true;
    }
    return false;
  }
  template <class F> void pieces(F f) const {
    int from = lo;
    while (from < p && !t[from]) from++;
    if (from == p) return;
    for (int i = from + 1; i < p; i++) if (t[i] == t[i - 1]) { f(i - from); from = i; }
    f(p - from);
  }
  Machine(const vector<int> &v, int half, int state = 0) : t(2 * half, 0), p(half), s(state) {
    int len = 0;
    for (int n : v) len += n;
    lo = p - len;
    int q = lo, b = 1;
    for (int n : v) { for (int j = 0; j < n; j++) { t[q++] = b; b ^= 1; } b ^= 1; }
  }
};

vector<int> random_list(mt19937_64 &g) {
  vector<int> v;
  int m = 1 + g() % 16, holes = g() % 30;
  for (int i = 0; i < m; i++) {
    if ((int)(g() % 100) < holes) { v.push_back(2 + 2 * (g() % 6)); v.push_back(2 + 2 * (g() % 6)); }
    else v.push_back(1 + 2 * (g() % (g() % 2 ? 3 : 14)));
  }
  return v;
}

int main(int argc, char **argv) {
  if (argc < 5) { puts("see the comment at the top"); return 2; }
  Automaton d(argv[1]);
  bool seven[4096] = {};
  for (int s : SEVEN) seven[s] = true;
  if (!strcmp(argv[2], "run")) {
    Machine m({}, 1 << 21, argv[3][0] - 'A');
    long budget = atof(argv[4]), stops = 0, bad = 0;
    map<int, long> count;
    while (m.next_rest(budget)) {
      stops++;
      int s = 0;
      m.pieces([&](int n) { s = d.step(s, n); count[s]++; });
      bad += d.halts[s];
    }
    printf("start %s: %ld stops, %ld marked H, halted %d, steps left %ld; state=visits:", argv[3], stops, bad, m.halted, budget);
    for (auto &x : count) printf(" %d=%ld", x.first, x.second);
    puts("");
    return 0;
  }
  if (argc < 6) return 2;
  mt19937_64 g(atol(argv[3]));
  long count = atol(argv[4]), steps = atof(argv[5]);
  if (!strcmp(argv[2], "test")) {
    long halt = 0, missed = 0, extra = 0, in7 = 0, halt7 = 0;
    for (long i = 0; i < count; i++) {
      vector<int> v = random_list(g);
      int s = 0;
      bool in = true;
      for (int n : v) { s = d.step(s, n); in &= seven[s]; }
      Machine m(v, 1 << 13);
      for (long k = 0; k < steps && !m.halted; k++) if (!m.step()) break;
      halt += m.halted;
      missed += m.halted && !d.halts[s];
      extra += !m.halted && d.halts[s];
      in7 += in;
      halt7 += in && m.halted;
    }
    printf("%ld lists: %ld halt; the automaton misses %ld halts and predicts %ld that do not come; %ld lists stay in the seven states, %ld of them halt\n",
           count, halt, missed, extra, in7, halt7);
  } else {
    long stops = 0, left = 0, halt = 0, returned = 0;
    for (long i = 0; i < count;) {
      vector<int> v = random_list(g);
      bool in = true;
      int s = 0;
      for (int n : v) { s = d.step(s, n); in &= seven[s]; }
      if (!in) continue;
      i++;
      Machine m(v, 1 << 14);
      long budget = steps;
      bool was = true;
      while (m.next_rest(budget)) {
        stops++;
        int z = 0;
        bool now = true;
        m.pieces([&](int n) { z = d.step(z, n); now &= seven[z]; });
        left += was && !now;
        returned += !was && now;
        was = now;
      }
      halt += m.halted;
    }
    printf("%ld lists, %ld stops: the seven states left %ld times and reached again %ld times, %ld halts\n", count, stops, left, returned, halt);
  }
}
