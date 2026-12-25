// Can the runs of 1s in the irregular part of a wall machine have a limit? (holdouts/WALL_SCREEN.md, "Do the runs of ones have a limit?")
//
//   g++ -O2 -o run_growth run_growth.cpp
//   ./run_growth record MACHINE END STEPS          longest inner run of 1s in the real tape, by decade of steps
//   ./run_growth pairs MACHINE END MAXLEN ZEROS    left parts u^m v^m beside the regular stretch: which lead to runs that grow with m?
//   ./run_growth climb MACHINE END PERIOD STEPS CELLS SECONDS
//                                                  hill climbing over left parts of CELLS cells for the longest run
// END is the side of the wall (R or L; for L the machine is mirrored). record reads the tape at every 20th new cell at the wall and
// counts runs of 1s that lie before the last 0 more than 15 cells from the end, so a tail of 1s is not counted. pairs takes
// words of up to MAXLEN cells with at most ZEROS 0s in a row. climb uses only left parts whose windows of 10 cells all occur in the
// irregular part of the real tape (regular stretch of the given PERIOD cut off) and that have at most 8 ones in a row. In pairs and climb the
// left part stands on blank tape, followed by the last 300 cells of a real tape; a run counts if it ends before those cells.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned char u8;

static const int NEED = 300, WINDOW = 10, MOST = 8;
static int W[12], D[12], S[12];
static vector<u8> wall;  // the last NEED cells of a real tape, head on the last one, in state wall_state
static int wall_state;

static void parse(const char *text, bool mirror) {
  string m;
  for (const char *q = text; *q; q++)
    if (*q != '_') m += *q;
  for (int i = 0; i < 12; i++) {
    if (m[3 * i] == '-') { S[i] = -1; continue; }
    W[i] = m[3 * i] - '0';
    D[i] = (m[3 * i + 1] == 'R') != mirror ? 1 : -1;
    S[i] = m[3 * i + 2] - 'A';
  }
}

struct Run {  // the run from blank tape; stop() is asked at every new cell at the wall
  vector<u8> t = vector<u8>(1 << 24, 0);
  long lo = 1 << 23, hi = lo, p = lo, n = 0;
  int s = 0;
  template <class F> void go(F stop) {
    for (;; n++) {
      if (p > hi) { hi = p; if (stop()) return; }
      int k = 2 * s + t[p];
      if (S[k] < 0) { puts("halt"); exit(1); }
      t[p] = W[k]; p += D[k]; s = S[k];
      if (p < lo) lo = p;
      if (p < 10 || p > (long)t.size() - 10) { puts("tape too short"); exit(1); }
    }
  }
  void keep() { wall.assign(t.begin() + hi - NEED + 1, t.begin() + hi + 1); wall_state = s; }
};

static int longest(const string &left, long steps) {
  static vector<u8> t;
  const int margin = 3000, edge = margin + left.size();
  t.assign(edge + NEED + margin, 0);
  for (size_t i = 0; i < left.size(); i++) t[margin + i] = left[i] == '1';
  copy(wall.begin(), wall.end(), t.begin() + edge);
  int p = edge + NEED - 1, s = wall_state, before = 0, best = 0;
  for (long n = 0; n < steps; n++) {
    int k = 2 * s + t[p];
    if (S[k] < 0) break;
    if (D[k] != before && t[p]) {  // a turn inside a run of 1s
      int i = p, j = p;
      while (t[i]) i--;
      while (t[j]) j++;
      if (j <= edge) best = max(best, j - i - 1);
    }
    before = D[k];
    t[p] = W[k]; p += D[k]; s = S[k];
    if (p < 4 || p > (int)t.size() - 4) break;
  }
  return best;
}

static int record(double steps) {
  Run r;
  long next = 100000, visits = 0;
  int best = 0;
  r.go([&] {
    while (r.n > next) { printf("%g steps: %d\n", (double)next, best); fflush(stdout); next *= 10; best = 0; }
    if (r.n > steps) return true;
    if (++visits % 20) return false;
    long b = r.hi - 15;
    while (b > r.lo && r.t[b]) b--;
    int run = 0;
    for (long i = r.lo; i < b; i++) { run = r.t[i] ? run + 1 : 0; best = max(best, run); }
    return false;
  });
  return 0;
}

static string repeat(const string &w, int cells) { string l; while ((int)l.size() < cells) l += w; return l; }

static int pairs(int maxlen, int zeros) {
  Run r;
  r.go([&] { return r.n > 1000000; });
  r.keep();
  vector<string> words;
  for (int n = 2; n <= maxlen; n++)
    for (int x = 0; x < 1 << n; x++) {
      string a;
      for (int i = 0; i < n; i++) a += char('0' + (x >> i & 1));
      bool ok = a.find('0') != string::npos && (a + a).find(string(zeros + 1, '0')) == string::npos;
      for (int q = 1; q < n; q++) if (n % q == 0 && a.substr(q) == a.substr(0, n - q)) ok = false;
      if (ok) words.push_back(a);
    }
  long all = 0;
  vector<pair<int, string>> grow;
  for (auto &u : words) for (auto &v : words) {
    all++;
    int l1 = longest(repeat(u, 60) + repeat(v, 60), 200000), l2 = longest(repeat(u, 120) + repeat(v, 120), 200000);
    if (l2 < l1 + 8) continue;
    int l3 = longest(repeat(u, 240) + repeat(v, 240), 600000);
    if (l3 >= l2 + 16 && l3 >= 60)
      grow.push_back({l3, "(" + u + ")^m (" + v + ")^m: " + to_string(l1) + " " + to_string(l2) + " " + to_string(l3)});
  }
  sort(grow.rbegin(), grow.rend());
  printf("%ld pairs, %zu with growing runs (each half 60, 120, 240 cells)\n", all, grow.size());
  for (auto &g : grow) puts(g.second.c_str());
  return 0;
}

static int climb(int period, double steps, int cells, double seconds) {
  Run r;
  string corpus;
  unordered_set<string> seen;
  long next = 1000000;
  r.go([&] {
    if (r.n <= next) return false;
    r.keep();
    long b = r.hi - 15;
    while (r.t[b] == r.t[b - period]) b--;
    string x;
    for (long i = max(r.lo, b - period - 40000); i < b - period; i++) x += char('0' + r.t[i]);
    corpus = x + corpus.substr(0, 200000);
    for (int i = 0; i + WINDOW <= (int)x.size(); i++) seen.insert(x.substr(i, WINDOW));
    next += (long)(steps / 200);
    return r.n > steps;
  });
  auto fine = [&](const string &w, int a, int b) {
    if (w.find(string(MOST + 1, '1')) != string::npos) return false;
    for (int i = max(0, a - WINDOW); i <= b && i + WINDOW <= (int)w.size(); i++) if (!seen.count(w.substr(i, WINDOW))) return false;
    return true;
  };
  mt19937 g(cells);
  clock_t t0 = clock();
  auto late = [&] { return (clock() - t0) / (double)CLOCKS_PER_SEC > seconds; };
  int all = 0, natural = 0;
  string best;
  while (!late()) {
    string w = corpus.substr(g() % (corpus.size() - cells), cells);
    if (!fine(w, 0, cells)) continue;
    int now = longest(w, 200000);
    natural = max(natural, now);
    for (int stale = 0; stale < 400 && !late();) {
      int l = min(1 + (int)(g() % 30), cells / 2), a = g() % (cells - l);
      string u = w;
      u.replace(a, l, corpus.substr(g() % (corpus.size() - l), l));
      if (u == w || !fine(u, a, a + l)) continue;
      int x = longest(u, 200000);
      stale = x > now ? 0 : stale + 1;
      if (x >= now) { now = x; w = u; }
    }
    if (now > all) { all = now; best = w; }
  }
  printf("%d cells, %zu windows: %d from pieces of the real tape, %d after climbing\n%s\n", cells, seen.size(), natural, all, best.c_str());
  return 0;
}

int main(int c, char **v) {
  if (c < 5) { puts("usage: see the head of this file"); return 1; }
  parse(v[2], v[3][0] == 'L');
  string mode = v[1];
  if (mode == "record") return record(atof(v[4]));
  if (mode == "pairs" && c > 5) return pairs(atoi(v[4]), atoi(v[5]));
  if (mode == "climb" && c > 7) return climb(atoi(v[4]), atof(v[5]), atoi(v[6]), atof(v[7]));
  return 1;
}
