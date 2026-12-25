// The tape at the visits to the left end, as a list of block lengths, and what one round trip does to it.
//
// A visit: the head is in state C on a 0 and everything to its left is blank. Class V: to the right of the head the
// tape is  0 1^r1 0 1^r2 0 ... 0 1^rk  (then blank), k >= 2, with r1 odd >= 3, r2 .. r(k-1) odd >= 5, rk >= 1.
// A round trip runs from one visit to the next one.
//
//   visit_class run STEPS            both machines of this table (start states A and C): which visits are outside V
//   visit_class all HI KMAX          every tape of V with r1 <= 17, inner blocks and last block <= HI, 2 <= k <= KMAX: one round trip
//   visit_class sample N HI K SEED P N random tapes of V (k-2 < K; an inner block is 5 or 7, or with chance P% any odd
//                                    length up to HI): the round trip in which it halts, followed for 30 round trips
//
// g++ -O2 -o visit_class visit_class.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;

// 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA
static const int W[6][2] = {{1, 1}, {0, 1}, {1, 1}, {1, 0}, {-1, 1}, {0, 0}};
static const int D[6][2] = {{1, -1}, {-1, 1}, {1, 1}, {-1, 1}, {0, -1}, {-1, -1}};
static const int T[6][2] = {{1, 3}, {2, 2}, {0, 3}, {4, 1}, {-1, 5}, {2, 0}};

struct Sim {
  vector<char> t;
  int x, s, left, right;  // left: leftmost 1 written so far; right: rightmost cell visited
  explicit Sim(int size) : t(size, 0), x(size / 2), s(0), left(size / 2), right(size / 2) {}
  bool step() {  // false when the machine halts
    int b = t[x];
    if (W[s][b] < 0) return false;
    t[x] = W[s][b];
    if (t[x] && x < left) left = x;
    int n = T[s][b];
    x += D[s][b];
    s = n;
    if (x > right) right = x;
    if (x < 40 || x + 40 >= (int)t.size()) { fprintf(stderr, "tape too small\n"); exit(2); }
    return true;
  }
  bool visit() const {
    if (s != 2 || t[x] || x > left + 1) return false;
    for (int j = 1; j < 40; j++) if (t[x - j]) return false;
    return right > x;
  }
  bool blocks(vector<int> &r) const {  // the list, if the tape has the form 0 1^r1 0 1^r2 ... ; false otherwise
    r.clear();
    int e = right;
    while (e > x && !t[e]) e--;
    if (e == x || t[x + 1]) return false;
    int run = 0;
    for (int q = x + 2; q <= e + 1; q++) {
      if (q <= e && t[q]) run++;
      else { if (!run) return false; r.push_back(run); run = 0; }
    }
    return true;
  }
  void load(const vector<int> &r) {
    fill(t.begin(), t.end(), 0);
    x = t.size() / 3;
    s = 2;
    int q = x + 2;
    left = q;
    for (int k : r) { for (int j = 0; j < k; j++) t[q++] = 1; q++; }
    right = q;
  }
};
static bool in_v(const vector<int> &r) {
  if (r.size() < 2 || r[0] < 3 || !(r[0] & 1)) return false;
  for (size_t i = 1; i + 1 < r.size(); i++) if (r[i] < 5 || !(r[i] & 1)) return false;
  return true;
}
static string str(const vector<int> &r) { string z; for (int k : r) z += (z.empty() ? "" : " ") + to_string(k); return z; }

int main(int c, char **v) {
  if (c >= 3 && !strcmp(v[1], "run")) {
    for (int start : {0, 2}) {
      Sim m(2000000);
      m.s = start;
      long steps = atof(v[2]), visits = 0, out = 0, last = -1;
      map<int, long> first;
      vector<int> r;
      for (long i = 0; i < steps; i++) {
        if (m.visit()) {
          visits++;
          if (m.blocks(r) && in_v(r)) first[r[0]]++; else { out++; last = i; }
        }
        if (!m.step()) { printf("HALT at step %ld\n", i); break; }
      }
      printf("start state %c: %ld visits, %ld outside V (the last at step %ld); first blocks", 'A' + start, visits, out, last);
      for (auto &e : first) printf(" %d:%ld", e.first, e.second);
      puts("");
    }
  } else if (c >= 4 && !strcmp(v[1], "all")) {
    int hi = atoi(v[2]), kmax = atoi(v[3]);
    Sim m(3000);
    for (int r1 = 3; r1 <= 17; r1 += 2) {
      long tapes = 0, halts = 0, out = 0;
      map<int, long> next;
      for (int k = 2; k <= kmax; k++) {
        vector<int> r(k, 5), l;
        r[0] = r1; r[k - 1] = 1;
        for (;;) {
          tapes++;
          m.load(r);
          bool alive = m.step();
          while (alive && !m.visit()) alive = m.step();
          if (!alive) halts++;
          else if (m.blocks(l) && in_v(l)) next[l[0]]++;
          else { if (!out++) printf("  leaves V: %s -> %s\n", str(r).c_str(), str(l).c_str()); }
          int j = 1;
          for (; j < k; j++) { r[j] += j == k - 1 ? 1 : 2; if (r[j] <= hi) break; r[j] = j == k - 1 ? 1 : 5; }
          if (j == k) break;
        }
      }
      printf("r1 = %d: %ld tapes, %ld halt, %ld leave V; next r1", r1, tapes, halts, out);
      for (auto &e : next) printf(" %d:%ld", e.first, e.second);
      puts("");
    }
  } else if (c >= 7 && !strcmp(v[1], "sample")) {
    long n = atof(v[2]);
    int hi = atoi(v[3]), kk = atoi(v[4]), pct = atoi(v[6]);
    mt19937 g(atoi(v[5]));
    Sim m(6000);
    map<pair<int, int>, long> h;
    map<int, long> tot;
    long out = 0;
    vector<int> l;
    for (long i = 0; i < n; i++) {
      vector<int> r{3 + 2 * (int)(g() % 10)};
      for (int j = g() % kk; j > 0; j--) r.push_back((int)(g() % 100) < pct ? 5 + 2 * (int)(g() % ((hi - 3) / 2)) : 5 + 2 * (int)(g() % 2));
      r.push_back(1 + g() % hi);
      tot[r[0]]++;
      m.load(r);
      for (int trip = 1; trip <= 30; trip++) {
        bool alive = m.step();
        while (alive && !m.visit()) alive = m.step();
        if (!alive) { h[{r[0], trip}]++; break; }
        if (!m.blocks(l) || !in_v(l)) out++;
      }
    }
    printf("%ld tapes, up to 30 round trips each; %ld visits outside V\n", n, out);
    for (auto &e : h) printf("r1 = %d: %ld of %ld halt in round trip %d\n", e.first.first, e.second, tot[e.first.first], e.first.second);
  } else { fprintf(stderr, "see the header\n"); return 1; }
}
