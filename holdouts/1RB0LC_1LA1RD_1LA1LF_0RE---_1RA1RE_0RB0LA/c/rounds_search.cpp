// rounds_search.cpp : the run of X(0, M, b) from the end of round 1 to the end of round 4, for b = B + 3 i with a
// symbolic i, as commands for `check` of lean/Sym.lean.
//
//   g++ -O2 -o rounds_search rounds_search.cpp
//   ./rounds_search B       about 1 minute; prints the commands, then the last state: head, a, b of the one count
//                           a + b i that depends on i, and the two sides (see `text`)
//
// The same search as in py/rounds_lean.py, which has the explanations: a side is a list of cells and of blocks
// (form, j, n), n tokens t_(3j+2) with n = a + b i + c x + d y; three states at equal distance that differ by the same
// constants propose a loop, tested by one symbolic period.  Nothing here is trusted: Lean repeats every move.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <string>
#include <vector>
using namespace std;

struct Lin {
  int a, b, c, d;
  bool operator==(const Lin &o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
};
enum { O, I, T, W, V };                       // a cell, or the form of a block
struct Item {
  short form, j;
  Lin n;                                      // zero for a cell
  bool operator==(const Item &o) const { return form == o.form && j == o.j && n == o.n; }
};
typedef vector<Item> Side;                    // nearest item last

const char *TABLE = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";
struct Stuck {};

struct State {
  Side l, r;
  int q = 0;
  bool lc = false;                            // the head is about to read the first cell of the left side

  static void cell(Side &s, int c) { s.push_back({(short)c, 0, {0, 0, 0, 0}}); }
  static void push(Side &s, int f, int j, Lin n) {
    if (n == Lin{0, 0, 0, 0}) return;
    if (!s.empty() && s.back().form == f && s.back().j == j) {
      Lin &m = s.back().n;
      m = {m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d};
    } else s.push_back({(short)f, (short)j, n});
  }
  static void unroll(Side &s, Item x) {
    if (x.n.a < 1) throw Stuck();
    x.n.a--;
    push(s, x.form, x.j, x.n);
    if (x.form == T) { cell(s, O); for (int k = 0; k < 3 * x.j + 2; k++) { cell(s, I); cell(s, O); } }
    if (x.form == W) { cell(s, O); cell(s, I); cell(s, O); for (int k = 0; k < 3 * x.j + 1; k++) { cell(s, O); cell(s, I); } }
    if (x.form == V) { for (int k = 0; k < 3 * x.j; k++) { cell(s, O); cell(s, I); } cell(s, O); for (int k = 0; k < 4; k++) cell(s, I); }
  }
  // the size of r without the spelled token t_(3j+2) it starts with, or -1
  static int parse(const Side &r, int &j) {
    int i = r.size() - 1, k = 0;
    while (i >= 1 && r[i].form == O && r[i - 1].form == I) { k++; i -= 2; if (k > 26) return -1; }
    if (k % 3 != 2 || i < 0 || r[i].form != O) return -1;
    j = (k - 2) / 3;
    return i;
  }
  static void ending(Side &s) { cell(s, O); cell(s, I); cell(s, I); }

  void move() {
    if (lc) {
      Item x = l.empty() ? Item{O, 0, {0, 0, 0, 0}} : l.back();
      if (!l.empty()) l.pop_back();
      if (x.form < T) { r.push_back(x); lc = false; }
      else if (q == 0) push(r, W, x.j, x.n);
      else unroll(l, x);
      return;
    }
    Item x = r.empty() ? Item{O, 0, {0, 0, 0, 0}} : r.back();
    size_t m = l.size(), n = r.size();
    bool ready = q == 0 && m >= 3 && l[m - 1].form == I && l[m - 2].form == I && l[m - 3].form == O;
    if (x.form >= T) {
      r.pop_back();
      if (ready && x.form == T) { l.resize(m - 3); push(l, V, x.j, x.n); ending(l); }
      else unroll(r, x);
      return;
    }
    if (x.form == O && n > 3 && r[n - 2].form == I && r[n - 3].form == O && r[n - 4].form == W) {
      Item y = r[n - 4];
      r.resize(n - 4);
      cell(r, O); cell(r, I); cell(r, O);
      push(r, T, y.j, y.n);
      return;
    }
    int j = 0, rest = ready && x.form == O ? parse(r, j) : -1;
    if (rest >= 0) { r.resize(rest); l.resize(m - 3); push(l, V, j, {1, 0, 0, 0}); ending(l); return; }
    if (n) r.pop_back();
    const char *e = TABLE + 7 * q + 3 * x.form;
    if (*e == '-') throw Stuck();
    q = e[2] - 'A';
    if (e[1] == 'R') cell(l, e[0] - '0');
    else { cell(r, e[0] - '0'); lc = true; }
  }

  bool same_shape(const State &o) const {
    auto f = [](const Item &x, const Item &y) { return x.form == y.form && x.j == y.j; };
    return q == o.q && lc == o.lc && l.size() == o.l.size() && r.size() == o.r.size() &&
           equal(l.begin(), l.end(), o.l.begin(), f) && equal(r.begin(), r.end(), o.r.begin(), f);
  }
  bool operator==(const State &o) const { return q == o.q && lc == o.lc && l == o.l && r == o.r; }

  template <class F> void counts(F f) {       // f(place among all items, count) for every block
    size_t k = 0;
    for (Side *s : {&l, &r}) for (Item &x : *s) { if (x.form >= T) f(k, x.n); k++; }
  }
};

struct Loop { State t, after; int times, slope; };

// a loop starting at s0, where s1 and s2 are the states one and two periods (`moves` moves) later
bool find_loop(State &s0, State &s1, State &s2, long moves, int p, int left_a, int left_b, Loop &out) {
  if (!s0.same_shape(s1) || !s1.same_shape(s2)) return false;
  vector<Lin> c0, c1, c2;
  s0.counts([&](size_t, Lin &n) { c0.push_back(n); });
  s1.counts([&](size_t, Lin &n) { c1.push_back(n); });
  s2.counts([&](size_t, Lin &n) { c2.push_back(n); });
  size_t N = c0.size();
  vector<int> diff(N);
  int slope = INT_MAX;
  for (size_t i = 0; i < N; i++) {
    diff[i] = c1[i].a - c0[i].a;
    if (c1[i].b != c0[i].b || c2[i].b != c1[i].b || c2[i].a - c1[i].a != diff[i]) return false;
    if (diff[i] < 0 && c0[i].b % -diff[i] == 0) slope = min(slope, c0[i].b / -diff[i]);
  }
  if (slope == INT_MAX || slope == 0) return false;
  for (size_t i = 0; i < N; i++) if (diff[i] < 0 && c0[i].b < slope * -diff[i]) return false;
  for (int rest = 0; rest < 12; rest++) {
    int times = INT_MAX;
    for (size_t i = 0; i < N; i++) if (diff[i] < 0 && c0[i].b == slope * -diff[i]) {
      int room = c0[i].a - rest;
      times = min(times, room < 0 ? -1 : room / -diff[i]);
    }
    if (left_b == slope * p) times = min(times, left_a / p);
    if (times < 1) return false;
    State t = s0, now, next, after;
    size_t i = 0;
    t.counts([&](size_t, Lin &n) {
      int d = diff[i++];
      n = d >= 0 ? Lin{n.a, n.b, d, 0} : Lin{n.a + d * times, n.b + d * slope, 0, -d};
    });
    now = next = after = t;
    now.counts([](size_t, Lin &n) { n.a += n.d; });
    next.counts([](size_t, Lin &n) { n.a += n.c; });
    after.counts([&](size_t, Lin &n) { n = {n.a + n.c * times, n.b + n.c * slope, 0, 0}; });
    try { for (long k = 0; k < moves; k++) now.move(); } catch (Stuck) { continue; }
    if (now == next) { out = {t, after, times, slope}; return true; }
  }
  return false;
}

string marks(const Side &s) {                 // the changing counts by their place, nearest first
  string out;
  for (size_t i = 0; i < s.size(); i++) {
    const Item &x = s[s.size() - 1 - i];
    if (x.form < T || (!x.n.c && !x.n.d)) continue;
    char w[99];
    snprintf(w, sizeof w, "(%zu, ⟨%d, %d, %d, %d⟩)", i, x.n.a, x.n.b, x.n.c, x.n.d);
    out += (out.empty() ? "" : ", ") + string(w);
  }
  return "[" + out + "]";
}

// the commands for the run from s up to a + b i arrivals at the left end; s becomes the state there
vector<string> search(State &s, int a, int b) {
  struct Past { long moves; State s; };
  vector<string> commands;
  deque<Past> history;
  long moves = 0, done = 0;
  int seen_a = 0, seen_b = 0;
  bool away = true;
  while (seen_a != a || seen_b != b) {
    for (;;) {
      s.move();
      moves++;
      bool blocks = false;
      for (size_t i = s.l.size(), k = 0; i-- > 0 && k < 15; k++) blocks |= s.l[i].form >= T;
      if (s.l.size() < 6 && !blocks) { if (away) { away = false; break; } }
      else if (!away && (blocks || s.l.size() > 14)) away = true;
    }
    seen_a++;
    if (seen_b == b && seen_a > a) { fprintf(stderr, "passed the target\n"); exit(1); }
    history.push_back({moves, s});
    if (history.size() > 13) history.pop_front();
    for (int p = 1; p < 7 && 2 * p < (int)history.size(); p++) {
      Past &old = history[history.size() - 1 - 2 * p], &mid = history[history.size() - 1 - p];
      Loop loop;
      if (!find_loop(old.s, mid.s, s, mid.moves - old.moves, p, a - seen_a + 2 * p, b - seen_b, loop)) continue;
      char w[99];
      commands.push_back(".run " + to_string(old.moves - done));
      snprintf(w, sizeof w, " ⟨%d, %d, 0, 0⟩ %ld", loop.times, loop.slope, mid.moves - old.moves);
      commands.push_back(".loop " + marks(loop.t.l) + " " + marks(loop.t.r) + w);
      seen_a += p * loop.times - 2 * p;
      seen_b += p * loop.slope;
      s = loop.after;
      fprintf(stderr, "arrival %d + %d i: loop of %d arrivals, %d + %d i times\n", seen_a, seen_b, p, loop.times, loop.slope);
      history.clear();
      done = moves;
      break;
    }
  }
  if (moves > done) commands.push_back(".run " + to_string(moves - done));
  return commands;
}

// a side, nearest first: cells O and I, and blocks as their number (nothing for 1, n for the one count that depends on i)
// and a letter, a + j for the form W and p + j for the form T
string text(const Side &s, Lin &gap) {
  string out;
  for (size_t i = s.size(); i-- > 0;) {
    const Item &x = s[i];
    if (x.form < T) { out += "OI"[x.form]; continue; }
    if (x.n.b) { gap = x.n; out += 'n'; }
    else if (x.n.a != 1) out += to_string(x.n.a);
    out += (x.form == W ? 'a' : 'p') + x.j;
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  int b = atoi(argv[1]);
  State s;
  for (const char *p = "10111110111110101010101010111011"; *p; p++) State::cell(s.l, *p - '0');
  State::push(s.r, T, 0, {1, 0, 0, 0}); State::push(s.r, T, 1, {b, 3, 0, 0}); State::push(s.r, T, 0, {3, 0, 0, 0});
  State::push(s.r, T, 2, {1, 0, 0, 0}); State::push(s.r, T, 0, {6, 0, 0, 0});
  search(s, 6 * b + 95, 18);                  // the end of round 1
  vector<string> c = search(s, 930 * b - 1871, 2790);
  for (size_t i = 0; i < c.size(); i++) printf("%s%s", i ? ", " : "[", c[i].c_str());
  Lin gap{};
  string l = text(s.l, gap), r = text(s.r, gap);
  printf("]\n%s %d %d %s %s\n", s.lc ? "true" : "false", gap.a, gap.b, l.c_str(), r.c_str());
}
