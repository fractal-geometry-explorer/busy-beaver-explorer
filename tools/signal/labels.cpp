// labels CAP DRIVER SETTING... < machines: looks for a closed set of labelled tapes that never reaches the halting transition.
// Every gap between two cells has a label with two parts: a short form of the list of states in which the head crossed the gap, and a short form
// of the cells on the side away from the head. A fact is a cell with the labels of its two gaps, with or without the head on it. All facts that
// follow from the blank tape are listed; two facts fit together when they agree on the label of the common gap. No halt and an end of the
// list ("CLOSED") means that the machine never halts. "halt" means only that these labels are too coarse: the path may be a false one.
// Short form with U N P K: a word u of at most U letters repeated N+P times loses P copies (so the count is kept modulo P), and only the last K letters
// stay. A SETTING is U N P K for the crossings and U N P K for the cells, 8 numbers; "6 2 2 24 5 2 2 30" for example. K = 0 forgets everything.
// DRIVER - runs the whole machine. DRIVER DB runs only the half left of the start cell and sends the head in, in states D and B by turns, whenever
// it has left (for machines whose other half is proved to do that, lean/Signal.lean). At most CAP facts; 1e7 facts take about 0.35 GB.
// g++ -O2 -o labels labels.cpp && echo 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE | ./labels 1e7 DB 2 1 2 4 2 1 2 8
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U64;

int W[6][2], R[6][2], N[6][2];  // write, move right, next state (-1 = halt)

struct Short {
  int U, Nr, P, K, unit;  // unit: length of the shortest word looked at (crossings come in pairs, out and back)
  char zero;
  unordered_map<string, int> index;
  vector<string> name;
  unordered_map<long, int> memo;
  int intern(const string& s) {
    auto r = index.emplace(s, (int)name.size());
    if (r.second) name.push_back(s);
    return r.first->second;
  }
  bool shorten(string& s) const {
    for (int u = unit; u <= U; u += unit) {
      int need = u * (Nr + P), n = s.size();
      if (n < need) continue;
      if (s.compare(n - need + u, need - u, s, n - need, need - u) == 0) { s.resize(n - u * P); return true; }
    }
    return false;
  }
  int step(int label, int letter) {
    auto it = memo.find((long)label * 8 + letter);
    if (it != memo.end()) return it->second;
    string s = name[label] + char(zero + letter);
    if (zero == '0' && s == "0") s = "";  // blank cells in front of nothing
    while (shorten(s)) {}
    if ((int)s.size() > K) s = K ? "*" + s.substr(s.size() - K) : "";
    return memo[(long)label * 8 + letter] = intern(s);
  }
};

struct Label { int crossings, cells; };
// LEFT and RIGHT: a cell left or right of the head. HEAD: a cell with the head. TO_R, TO_L: the head crosses the gap a in state d, its label becomes c.
// WAIT: the driver has the head, a = label of its gap, b = phase. SENT: the driver has sent it, a = the new label.
enum Kind { RIGHT, LEFT, HEAD, TO_R, TO_L, WAIT, SENT };
struct Fact { int k, a, b, c, d; };

struct Search {
  Short H, C;
  unordered_map<U64, int> index;
  vector<Label> label;
  vector<U64> facts, table;
  size_t mask;
  explicit Search(size_t cap) {
    size_t q = 1;
    while (q < cap * 1.35) q *= 2;
    table.resize(q); mask = q - 1;
  }
  Fact get(size_t i) const {
    U64 x = facts[i];
    return {int(x & 7), int(x >> 9 & 0x3ffffff), int(x >> 3 & 7), int(x >> 35), int(x >> 6 & 7)};
  }
  void add(int k, int a, int b, int c, int d) {
    U64 x = (U64)c << 35 | (U64)a << 9 | d << 6 | b << 3 | k;
    size_t h = (x * 0x9E3779B97F4A7C15ull) >> 20 & mask;
    for (; table[h]; h = (h + 1) & mask) if (table[h] == x + 1) return;
    table[h] = x + 1; facts.push_back(x);
  }
  int make(int crossings, int cells, int headRight) {
    auto r = index.emplace((U64)crossings << 32 | (U64)cells << 1 | headRight, (int)label.size());
    if (r.second) label.push_back({crossings, cells});
    return r.first->second;
  }
  static vector<int>& at(vector<vector<int>>& v, int i) {
    if ((int)v.size() <= i) v.resize(max<size_t>(i + 1, v.size() * 2));
    return v[i];
  }
  const char* run(const string& driver, const int* g, size_t cap) {
    H = {g[0], g[1], g[2], g[3], 2, 'A', {}, {}, {}};
    C = {g[4], g[5], g[6], g[7], 1, '0', {}, {}, {}};
    index.clear(); label.clear(); facts.clear();
    fill(table.begin(), table.end(), 0);
    H.intern(""); C.intern("");
    int blankR = make(0, 0, 0), blankL = make(0, 0, 1), phases = driver.size();
    vector<int> driverCells;
    for (int i = 0; i < phases; i++) driverCells.push_back(C.intern(string("!") + char('a' + i)));
    vector<vector<int>> right, left, toR, toL, sent;  // facts by the label of the gap where they meet others
    add(LEFT, blankL, 0, blankL, 0);
    if (phases) add(WAIT, blankL, 0, 0, 0);
    else { add(RIGHT, blankR, 0, blankR, 0); add(HEAD, blankL, 0, blankR, 0); }
    size_t i = 0;
    for (; i < facts.size() && facts.size() < cap; i++) {
      Fact t = get(i);
      switch (t.k) {
        case RIGHT:
          at(right, t.a).push_back(i);
          for (int j : at(toR, t.a)) { Fact m = get(j); add(HEAD, m.c, t.b, t.c, m.d); }
          break;
        case LEFT:
          at(left, t.c).push_back(i);
          for (int j : at(toL, t.c)) { Fact m = get(j); add(HEAD, t.a, t.b, m.c, m.d); }
          break;
        case HEAD: {
          int n = N[t.d][t.b], w = W[t.d][t.b];
          if (n < 0) return "halt";
          if (R[t.d][t.b]) {
            int o = make(H.step(label[t.c].crossings, n), C.step(label[t.a].cells, w), 1);
            add(LEFT, t.a, w, o, 0); add(TO_R, t.c, 0, o, n);
          } else {
            int e = make(H.step(label[t.a].crossings, n), C.step(label[t.c].cells, w), 0);
            add(RIGHT, e, w, t.c, 0); add(TO_L, t.a, 0, e, n);
          }
          break;
        }
        case TO_R:
          at(toR, t.a).push_back(i);
          for (int j : at(right, t.a)) { Fact m = get(j); add(HEAD, t.c, m.b, m.c, t.d); }
          for (int j : at(sent, t.a)) add(WAIT, t.c, (get(j).b + 1) % phases, 0, 0);
          break;
        case TO_L:
          at(toL, t.a).push_back(i);
          for (int j : at(left, t.a)) { Fact m = get(j); add(HEAD, m.a, m.b, t.c, t.d); }
          break;
        case WAIT: {
          int n = driver[t.b] - 'A', e = make(H.step(label[t.a].crossings, n), driverCells[t.b], 0);
          add(TO_L, t.a, 0, e, n); add(SENT, e, t.b, 0, 0);
          break;
        }
        case SENT:
          at(sent, t.a).push_back(i);
          for (int j : at(toR, t.a)) add(WAIT, get(j).c, (t.b + 1) % phases, 0, 0);
          break;
      }
    }
    return i == facts.size() ? "CLOSED" : "room";
  }
};

int main(int c, char** v) {
  if (c < 11 || (c - 3) % 8) { fputs("labels CAP DRIVER SETTING... < machines   (8 numbers a setting, DRIVER - for none)\n", stderr); return 2; }
  size_t cap = atof(v[1]);
  string driver = strcmp(v[2], "-") ? v[2] : "", m;
  vector<int> g;
  for (int i = 3; i < c; i++) g.push_back(atoi(v[i]));
  Search s(cap);
  while (cin >> m) {
    for (int q = 0; q < 6; q++) for (int b = 0; b < 2; b++) {
      const char* p = &m[q * 7 + 3 * b];
      N[q][b] = p[2] == '-' ? -1 : p[2] - 'A'; W[q][b] = p[0] == '1'; R[q][b] = p[1] == 'R';
    }
    for (size_t k = 0; k < g.size(); k += 8) {
      const char* r = s.run(driver, &g[k], cap);
      printf("%s %zu %s facts %zu labels %zu\n", m.c_str(), k / 8, r, s.facts.size(), s.label.size());
      fflush(stdout);
      if (*r == 'C') break;
    }
  }
}
