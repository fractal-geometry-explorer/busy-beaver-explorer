// The block pattern that a halt of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE seems to need, tested by direct simulation.
//
// A tape at rest is a word that starts and ends in 1, with the head in state A on the blank cell right of it.  Cut it
// between equal neighbours into maximal alternating pieces; the list of their lengths describes the tape (a block
// S_k = 1 (01)^(k+1) is an odd piece of length 2k+3, a wall is a row of pieces of length 1, a leftover 00 is two
// neighbouring pieces of even length).  The PATTERN, right of a leftover 00, with d the length of the piece after it:
//   d = 2 mod 4 and the next piece has length 1; or
//   d = 0 mod 4, then any number of pieces of length 1 mod 4, then either a piece of length 3 mod 4 and a piece of
//   length 1, or a piece of length 2 mod 4 that ends in another 00; or
//   d = 1 (three 0s in a row).  If d is odd and larger, another 00 follows and the count starts again there.
//
//   g++ -O2 -std=c++17 -o pattern pattern.cpp
//   ./pattern random SEED COUNT STEPS   COUNT random tapes with the pattern and COUNT without: how many of each halt
//   ./pattern carry SEED COUNT STEPS    from COUNT random tapes without it, how often it is absent at one stop of the
//                                       head at the right end and present at the next
//   ./pattern run STATE STEPS           the same along the run from blank tape started in state STATE (A, B, C or D)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
using namespace std;

// 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE: write, move, next state
static const int W[6][2] = {{1, 1}, {1, 0}, {1, 1}, {1, 0}, {0, 1}, {0, 1}};
static const int MV[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {-1, -1}, {1, 1}, {-1, 1}};
static const int NX[6][2] = {{1, 0}, {2, 3}, {3, 1}, {4, 5}, {0, -1}, {1, 4}};

bool has_pattern(const vector<int> &pieces) {
  enum { Outside, AtHole, AfterTwo, Chain, Ended } s = Outside;
  for (int n : pieces) {
    bool even = n % 2 == 0;
    switch (s) {
      case Outside: if (even) s = AtHole; break;
      case AtHole:
        if (n == 1) return true;
        if (even) s = n % 4 == 2 ? AfterTwo : Chain;
        break;
      case Chain:
        if (n % 4 == 2) return true;
        if (n % 4 == 1) break;
        s = even ? AtHole : Ended;
        break;
      case AfterTwo:
      case Ended:
        if (n == 1) return true;
        s = even ? AtHole : Outside;
    }
  }
  return false;
}

struct Machine {
  vector<char> t;
  int p, s = 0, ones_right = 0;  // ones_right: number of 1s strictly right of the head
  int lo;                                 // no 1 left of this cell
  bool halted = false;
  void step() {
    int x = t[p];
    if (s == 4 && x) { halted = true; return; }
    t[p] = W[s][x];
    int m = MV[s][x];
    s = NX[s][x];
    if (m > 0) ones_right -= t[p + 1]; else ones_right += t[p];
    p += m;
    if (p < lo) lo = p;
    if (p < 2 || p + 3 > (int)t.size()) { puts("tape too short"); exit(2); }
  }
  bool at_rest() const { return s == 0 && !t[p] && !ones_right && t[p - 1]; }
  // direct run to the next stop at the right end; false if the step budget ends or the machine halts first
  bool next_rest(long &budget) {
    while (budget > 0) { step(); budget--; if (halted) return false; if (at_rest()) return true; }
    return false;
  }
  vector<int> pieces() const {
    vector<int> v;
    int a = lo;
    while (a < p && !t[a]) a++;
    int from = a;
    for (int i = a + 1; i < p; i++) if (t[i] == t[i - 1]) { v.push_back(i - from); from = i; }
    if (a < p) v.push_back(p - from);
    return v;
  }
  explicit Machine(const vector<int> &v, int half = 1 << 16) : t(2 * half, 0), p(half) {
    int len = 0;
    for (int n : v) len += n;
    lo = p - len;
    int q = lo, b = 1;
    for (int n : v) { for (int j = 0; j < n; j++) { t[q++] = b; b ^= 1; } b ^= 1; }
  }
};

vector<int> random_pieces(mt19937_64 &g) {
  for (;;) {
    vector<int> v{int(1 + 2 * (g() % 3))};
    int m = 1 + g() % 14;
    for (int i = 0; i < m; i++) {
      int k = g() % 10;
      if (k < 2) for (int z = 1 + g() % 7; z--;) v.push_back(1);
      else if (k < 4) { v.push_back(2 + 2 * (g() % 4)); v.push_back(2 + 2 * (g() % 4)); }
      else v.push_back(3 + 2 * (g() % 4));
    }
    int zeros = 0;
    for (int n : v) zeros += n % 2 == 0;
    if (zeros % 2 == 0) return v;  // so that the tape ends in 1
  }
}

int main(int argc, char **argv) {
  if (argc < 4) { puts("see the head of the source"); return 1; }
  if (!strcmp(argv[1], "run")) {
    Machine m({}, 1 << 19);
    m.s = argv[2][0] - 'A';
    long budget = atol(argv[3]), stops = 0, with = 0;
    while (m.next_rest(budget)) { stops++; if (has_pattern(m.pieces())) { if (!with++) printf("first at stop %ld\n", stops); } }
    printf("%s: %ld stops, the pattern is present at %ld of them\n", m.halted ? "HALT" : "no halt", stops, with);
    return 0;
  }
  mt19937_64 g(atoi(argv[2]));
  long count = atol(argv[3]), steps = atol(argv[4]);
  if (!strcmp(argv[1], "random")) {
    long n[2] = {0, 0}, halts[2] = {0, 0};
    while (n[0] < count || n[1] < count) {
      auto v = random_pieces(g);
      int k = has_pattern(v);
      if (n[k] >= count) continue;
      n[k]++;
      Machine m(v);
      for (long i = 0; i < steps && !m.halted; i++) m.step();
      halts[k] += m.halted;
    }
    printf("without the pattern %ld of %ld halt, with it %ld of %ld (within %ld steps)\n", halts[0], n[0], halts[1], n[1], steps);
  } else {
    long n = 0, pairs = 0, born = 0, halts = 0;
    while (n < count) {
      auto v = random_pieces(g);
      if (has_pattern(v)) continue;
      n++;
      Machine m(v);
      long budget = steps;
      bool seen = false;
      while (m.next_rest(budget)) {
        pairs++;
        if (has_pattern(m.pieces())) {  // stop here, and see whether this tape halts
          born++;
          seen = true;
          for (long i = 0; i < 20 * steps && !m.halted; i++) m.step();
          halts += m.halted;
          break;
        }
      }
      if (m.halted && !seen) halts++;
    }
    printf("%ld tapes, %ld pairs of stops, the pattern appears at %ld, halts %ld\n", n, pairs, born, halts);
  }
}
