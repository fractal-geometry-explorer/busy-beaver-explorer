// Block-length simulator for 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC.
//
// The tape is held as two stacks of blocks (word 0, 1 or 10, and a count), nearest the head last.  Three speedups:
//   - a block is crossed at once when the head leaves one copy of its word in the state it came in with;
//   - when the last turns repeat with constant changes of the counts, the repetition is applied many times, but only
//     while every shrinking count stays larger than the number of blocks the cycle touches;
//   - whole frames `L (10)^p D> 0 (10)^r R` go to the next frame by a rule proved in Lean, where one applies (by_rule).
// `check` compares the frames (a whole chain from (10)^11 counts as one) with the plain machine, cell for cell.
//
//   g++ -O2 -std=c++17 -o rounds rounds.cpp
//   ./rounds run SECONDS [FRAMES]    from blank tape; prints the frame reached, or HALT / FOREVER
//   ./rounds hunt DIR PAIRS          the same up to a tape with PAIRS pairs, saving its state in DIR every 5 minutes
//   ./rounds check STEPS             the frames against the plain machine for STEPS steps
//   ./rounds ends LO HI FRAMES       from random tapes (10)^x 0 (10)^y D> 0 (10)^11, seeds LO..HI-1: how each ends
#include <algorithm>
#include <chrono>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>

using ll = long long;
using std::string;
using std::vector;

static const char *TABLE[6][2] = {{"1RB", "1RF"}, {"1RC", "0RB"}, {"0RD", "1LF"},
                                  {"1LE", "1RE"}, {"1LA", "---"}, {"1RA", "0LC"}};
static const char *WORDS[3] = {"0", "1", "10"};
enum { ZERO, ONE, PAIR };

struct Block { int w; ll n; };
using Stack = vector<Block>;

// Append a word at the head side of a stack.  Pairs are kept as pairs: `1` then `0` (read left to right) is one.
static void push_left(Stack &s, int w, ll n) {
  if (n <= 0) return;
  if (w == ZERO) {
    if (s.empty()) return;  // blank
    if (s.back().w == ONE) {
      if (--s.back().n == 0) s.pop_back();
      push_left(s, PAIR, 1);
      push_left(s, ZERO, n - 1);
      return;
    }
  }
  if (!s.empty() && s.back().w == w) s.back().n += n; else s.push_back({w, n});
}

static void push_right(Stack &s, int w, ll n) {
  if (n <= 0 || (w == ZERO && s.empty())) return;
  if (w == ONE) {
    if (s.empty()) s.push_back({ZERO, 1});
    if (s.back().w == ZERO) {
      if (--s.back().n == 0) s.pop_back();
      push_right(s, PAIR, 1);
      push_right(s, ONE, n - 1);
      return;
    }
  }
  if (!s.empty() && s.back().w == w) s.back().n += n; else s.push_back({w, n});
}

struct Pass { int dir, state; string word; bool halt; };  // the head enters a word and leaves it
static Pass pass[6][2][3];

static Pass cross(int q, int right, string w) {
  int p = right ? 0 : (int)w.size() - 1;
  while (p >= 0 && p < (int)w.size()) {
    const char *t = TABLE[q][w[p] - '0'];
    if (t[0] == '-') return {0, 0, "", true};
    w[p] = t[0];
    p += t[1] == 'R' ? 1 : -1;
    q = t[2] - 'A';
  }
  return {p > 0, q, w, false};
}

struct Sim {
  Stack L, R;
  int state = 0, right = 1;  // the head stands between L and R and moves to the right or to the left
  bool halt = false, forever = false;
  ll moves = 0, rules = 0, frames = 0;  // block moves; frames whose successor came from a rule; frames passed
  struct Turn { int state; Stack L, R; ll moves; };
  std::deque<Turn> turns;

  void push_cells(bool left, const string &w) {
    if (left) for (char c : w) push_left(L, c - '0', 1);
    else for (size_t i = w.size(); i--;) push_right(R, w[i] - '0', 1);
  }

  void push_word(bool left, const string &w, ll n) {
    Stack &s = left ? L : R;
    auto put = left ? push_left : push_right;
    if (w.find_first_not_of(w[0]) == string::npos) { put(s, w[0] - '0', n * w.size()); return; }
    size_t h = w.size() / 2;
    if (w.size() % 2 == 0 && w.substr(0, h) == w.substr(h)) { push_word(left, w.substr(0, h), 2 * n); return; }
    if (w == "10") { put(s, PAIR, n); return; }
    if (w == "01") {
      put(s, left ? ZERO : ONE, 1);
      put(s, PAIR, n - 1);
      put(s, left ? ONE : ZERO, 1);
      return;
    }
    if (n >= 8) { fprintf(stderr, "unexpected word %s\n", w.c_str()); exit(1); }
    while (n--) push_cells(left, w);
  }

  // The head goes through (a copy of) the next block, or a whole block at once.
  void move() {
    Stack &s = right ? R : L;
    bool blank = s.empty();
    int w = blank ? ZERO : s.back().w;
    ll n = blank ? 1 : s.back().n;
    const Pass &a = pass[state][right][w];
    if (a.halt) { halt = true; return; }
    moves++;
    if (a.dir == right) {
      if (!blank && a.state == state) { s.pop_back(); push_word(right, a.word, n); return; }
      const Pass &b = pass[a.state][right][w];
      if (!blank && n >= 2 && !b.halt && b.dir == right && b.state == state) {
        if (n % 2) s.back().n = 1; else s.pop_back();
        push_word(right, right ? a.word + b.word : b.word + a.word, n / 2);
        return;
      }
      if (!blank && --s.back().n == 0) s.pop_back();
      push_word(right, a.word, 1);
    } else {
      if (!blank && --s.back().n == 0) s.pop_back();
      push_cells(!right, a.word);
    }
    state = a.state;
    right = a.dir;
  }

  static bool same_shape(const Stack &a, const Stack &b) {
    if (a.size() != b.size()) return false;
    for (size_t i = 0; i < a.size(); i++) {
      if (a[i].w != b[i].w) return false;
      if (a[i].n != b[i].n && a[i].w != PAIR && (a[i].n < 4 || b[i].n < 4 || (a[i].n - b[i].n) % 2)) return false;
    }
    return true;
  }

  // Run to the next time the head turns from left to right, then look for a repetition of the last turns.
  void turn() {
    for (bool was = right; !halt; was = right) {
      move();
      if (!was && right) break;
    }
    if (halt) return;
    turns.push_front({state, L, R, moves});
    if (turns.size() > 10) turns.pop_back();
    for (size_t p = 1; p <= 4 && 2 * p < turns.size(); p++) {
      const Turn &a = turns[0], &b = turns[p], &c = turns[2 * p];
      if (a.state != b.state || b.state != c.state || a.moves - b.moves != b.moves - c.moves) continue;
      if (!same_shape(a.L, b.L) || !same_shape(b.L, c.L) || !same_shape(a.R, b.R) || !same_shape(b.R, c.R)) continue;
      ll margin = a.moves - b.moves + 4, k = LLONG_MAX;
      bool ok = true;
      auto look = [&](const Stack &x, const Stack &y, const Stack &z) {
        for (size_t i = 0; i < x.size(); i++) {
          ll d = x[i].n - y[i].n;
          if (d != y[i].n - z[i].n || (d && z[i].n < margin)) ok = false;
          if (d < 0) k = std::min(k, (x[i].n - margin) / -d);
        }
      };
      look(a.L, b.L, c.L);
      look(a.R, b.R, c.R);
      if (!ok) continue;
      if (k == LLONG_MAX) { forever = true; return; }  // nothing shrinks
      if (k <= 0) continue;
      for (size_t i = 0; i < L.size(); i++) L[i].n += k * (a.L[i].n - b.L[i].n);
      for (size_t i = 0; i < R.size(); i++) R[i].n += k * (a.R[i].n - b.R[i].n);
      turns.clear();
      return;
    }
  }

  // The frame `L (10)^p D> 0 (10)^r R` (or nothing on the left).
  bool frame() const {
    if (state != 3 || !right || R.empty() || R.back().w != ZERO || R.back().n != 1) return false;
    if (!L.empty() && L.back().w != PAIR) return false;
    return !(L.size() > 1 && L.back().n == 1 && L[L.size() - 2].w == ONE);
  }

  // The frame's successor by the rules proved in lean/UsedUp.lean, lean/RightUp.lean and lean/Carry.lean, if one applies.
  bool by_rule() {
    size_t runs = R.size() / 2;  // the right side as runs of pairs with one-cell separators, or not covered
    if (runs * 2 != R.size()) return false;
    for (size_t i = 0; i < R.size(); i++)
      if (i % 2 ? R[i].n != 1 || R[i].w == PAIR : R[i].w != PAIR) return used_up();
    if (L.empty()) return carry();
    ll r = R[2 * runs - 2].n, s = runs > 1 ? R[2 * runs - 4].n : 0;
    int m = runs > 1 ? R[2 * runs - 3].w : ZERO;
    if (used_up()) return true;
    ll &p = L.back().n;
    if (runs == 1) {
      if (p < r + 2 + r % 2) return false;
      if (r == 11) {
        const ChainStep &c = whole_chain(p);
        p -= c.used;
        frames += c.steps - 1;
        return right_run(c.r);
      }
      p -= r + 1 + r % 2;
      return right_run(2 * r + 5 - r % 2);
    }
    if (runs > 2) return false;
    if (m == ZERO ? r % 2 : !(r % 2)) {
      if (p < r + 4) return false;
      p -= r + 3;
      return right_run(2 * r + s + 6);
    }
    if (m == ZERO) {
      ll used = r + s + 5 - s % 2;
      if (p < used + 1) return false;
      p -= used;
      return right_run(2 * r + 2 * s + 10 + s % 2);
    }
    if (p < r + 3 || s < 3) return false;
    p -= r + 2;
    L.push_back({ONE, 4 * r + 5});
    L.push_back({PAIR, s - 2});
    return right_run(11);
  }

  // A chain from (10)^11 as far as p pairs on the left pay for it: the steps, the pairs used and the run it ends with.
  struct ChainStep { ll steps, used, r; };
  static const ChainStep &whole_chain(ll p) {
    static const vector<ChainStep> table = [] {
      vector<ChainStep> t = {{0, 0, 11}};
      while (t.back().r < (1LL << 60)) {
        auto [steps, used, r] = t.back();
        t.push_back({steps + 1, used + r + 1 + r % 2, 2 * r + 5 - r % 2});
      }
      return t;
    }();
    size_t i = 63 - __builtin_clzll(p) > 4 ? 63 - __builtin_clzll(p) - 4 : 1;  // never too far
    while (p > table[i + 1].used) i++;
    return table[i];
  }

  bool right_run(ll n) {
    R = {{PAIR, n}, {ZERO, 1}};
    turns.clear();
    return true;
  }

  // Nothing on the left: all runs are carried over and a chain starts at (10)^11 (atC and atA in lean/Carry.lean).
  bool carry() {
    ll k = R[R.size() - 2].n, ones = 0;
    if (k < 3) return false;
    for (size_t i = 0; i + 2 < R.size(); i += 2)
      if (R[i].n < 7) return false;
    for (size_t i = R.size() - 2; i > 0; i -= 2) {
      int sep = R[i - 1].w;
      ll s = R[i - 2].n;
      if (!ones && sep == ZERO) { ones = s + 1; continue; }
      L.push_back({PAIR, ones ? k - 1 : k + 1});
      L.push_back({ones ? ONE : ZERO, 1});
      if (ones && sep == ONE) {
        L.push_back({PAIR, ones + 3});
        L.push_back({ZERO, 1});
      }
      k = sep == ZERO ? ones + 2 : ones ? s - 3 : s - 1;
      ones = sep == ZERO ? s - 1 : 0;
    }
    L.push_back({PAIR, ones ? k + ones + 1 : k - 1});
    return right_run(11);
  }

  // The left run is used up first: `L m (10)^p | (10)^r` becomes `L | (10)^a sep (10)^b`, with a separator m below
  // that is 0 (or nothing at all) or an odd number of ones.
  bool used_up() {
    ll p = L.empty() ? 0 : L.back().n;
    if (p < 2 || R.size() < 2 || R[R.size() - 2].w != PAIR) return false;
    ll r = R[R.size() - 2].n;
    if (p >= r || L.size() == 2 || (L.size() > 2 && L[L.size() - 3].w != PAIR)) return false;
    ll a = 2 * p, b = r - p;
    int sep = p % 2 ? ZERO : ONE;
    if (L.size() > 1) {
      const Block &below = L[L.size() - 2];
      if (below.w == ZERO && below.n != 1) return false;
      if (below.w == ONE) {
        if (below.n % 2 == 0) return false;
        a += (below.n - 1) / 2 - 1;
        b++;
        sep = p % 2 ? ONE : ZERO;
      }
      L.pop_back();
    }
    L.pop_back();
    R.pop_back();
    R.back().n = b;
    R.push_back({sep, 1});
    R.push_back({PAIR, a});
    R.push_back({ZERO, 1});
    turns.clear();
    return true;
  }

  // Run to the next frame; false if the run has ended.
  bool next_frame() {
    ll before = frames++;
    if (frame() && by_rule()) { rules += frames - before; return true; }
    do turn(); while (!halt && !forever && !frame());
    return !halt && !forever;
  }

  ll pairs() const {
    ll s = 0;
    for (auto *t : {&L, &R}) for (auto &b : *t) if (b.w == PAIR) s += b.n;
    return s;
  }

  string show() const {
    string o;
    auto add = [&](const Block &b) { o += string(b.w == PAIR ? "a" : b.w == ONE ? "1^" : "0^") + std::to_string(b.n) + " "; };
    for (auto &b : L) add(b);
    o += string(1, 'A' + state) + (right ? "> " : "< ");
    for (size_t i = R.size(); i--;) add(R[i]);
    return o;
  }

  // The cells of one side, nearest the head first, without the blank end.
  string cells(bool left) const {
    const Stack &s = left ? L : R;
    string o;
    for (size_t i = s.size(); i--;)
      for (ll k = 0; k < s[i].n; k++) o += left && s[i].w == PAIR ? "01" : WORDS[s[i].w];
    while (!o.empty() && o.back() == '0') o.pop_back();
    return o;
  }
};

static const char *ended(const Sim &s) { return s.halt ? "HALT" : s.forever ? "FOREVER" : "open"; }

static int run(double seconds, ll frames) {
  Sim s;
  auto t0 = std::chrono::steady_clock::now();
  ll n = 0;
  while (s.frames < frames && s.next_frame())
    if (++n % 65536 == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > seconds) break;
  printf("%s after %lld frames (%lld by a proved rule), %lld pairs on the tape\n%s\n", ended(s), s.frames, s.rules, s.pairs(),
         s.show().c_str());
  return 0;
}

// A frame as text: the counters, then the blocks of the left and of the right side.
static void save(const Sim &s, const string &dir, const char *name) {
  string path = dir + "/" + name, part = path + ".tmp";
  FILE *f = fopen(part.c_str(), "w");
  if (!f) { perror(part.c_str()); exit(1); }
  fprintf(f, "%lld %lld\n", s.frames, s.rules);
  for (auto *t : {&s.L, &s.R}) {
    fprintf(f, "%zu", t->size());
    for (auto &b : *t) fprintf(f, " %d %lld", b.w, b.n);
    fprintf(f, "\n");
  }
  fclose(f);
  rename(part.c_str(), path.c_str());
}

static void load(Sim &s, const string &path) {
  FILE *f = fopen(path.c_str(), "r");
  if (!f) return;
  bool ok = fscanf(f, "%lld %lld", &s.frames, &s.rules) == 2;
  for (auto *t : {&s.L, &s.R}) {
    size_t n = 0;
    ok = ok && fscanf(f, "%zu", &n) == 1;
    t->resize(n);
    for (auto &b : *t) ok = ok && fscanf(f, "%d %lld", &b.w, &b.n) == 2;
  }
  fclose(f);
  s.state = 3;
  if (!ok || !s.frame()) { fprintf(stderr, "bad state in %s\n", path.c_str()); exit(1); }
}

static int hunt(const string &dir, ll pairs) {
  Sim s;
  load(s, dir + "/state");
  auto last = std::chrono::steady_clock::now();
  auto report = [&](const char *name) {
    string path = dir + "/" + name, part = path + ".tmp";
    FILE *f = fopen(part.c_str(), "w");
    if (!f) { perror(part.c_str()); exit(1); }
    fprintf(f, "%s after %lld frames (%lld by a proved rule), %lld pairs: %s\n", ended(s), s.frames, s.rules, s.pairs(),
            s.show().c_str());
    fclose(f);
    rename(part.c_str(), path.c_str());
  };
  for (ll n = 1; s.next_frame(); n++) {
    if (n % 65536) continue;
    bool done = s.pairs() >= pairs;
    if (!done && std::chrono::duration<double>(std::chrono::steady_clock::now() - last).count() < 300) continue;
    last = std::chrono::steady_clock::now();
    save(s, dir, "state");
    report("PROGRESS");
    if (done) break;
  }
  report("RESULT");
  return 0;
}

static int check(ll steps) {
  vector<char> tape(1 << 24, '0');
  ll pos = tape.size() / 2, lo = pos, hi = pos - 1, found = 0;  // [lo, hi]: the cells between the outermost ones
  int q = 0;
  Sim s;
  ll seen = 0;
  string l, r;
  auto next = [&] {
    seen = s.frames;
    if (!s.next_frame()) return false;
    l = s.cells(true), r = s.cells(false);
    return true;
  };
  bool more = next();
  for (ll t = 0; t < steps && more; t++) {
    if (q == 3 && tape[pos] == '0' && std::max(0LL, pos - lo) == (ll)l.size() && hi - pos + 1 == (ll)r.size() &&
        !memcmp(&tape[pos], r.data(), r.size()) && std::equal(l.begin(), l.end(), std::reverse_iterator(&tape[pos]))) {
      found++;
      more = next();
    }
    const char *a = TABLE[q][tape[pos] - '0'];
    tape[pos] = a[0];
    if (a[0] == '1') lo = std::min(lo, pos), hi = std::max(hi, pos);
    while (lo <= hi && tape[lo] == '0') lo++;
    while (hi >= lo && tape[hi] == '0') hi--;
    pos += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
  }
  printf("%lld frames checked in order, up to frame %lld (%lld cells), in %lld steps\n", found, seen, hi - lo + 1, steps);
  return 0;
}

static int ends(ll lo, ll hi, ll frames) {
  std::map<string, int> count;
  std::set<string> seen;
  for (ll seed = lo; seed < hi; seed++) {
    std::mt19937_64 g(seed * 7919 + 13);
    Sim s;
    s.state = 3;
    s.L = {{PAIR, 300 + (ll)(g() % 2000)}, {ZERO, 1}, {PAIR, 300 + (ll)(g() % 2000)}};
    s.R = {{PAIR, 11}, {ZERO, 1}};
    string before, last;
    do before = last, last = s.show(); while (s.frames < frames && s.next_frame());
    count[ended(s)]++;
    if ((s.halt || s.forever) && seen.insert(last).second)
      printf("%s: %s-> %s-> %s\n", ended(s), before.c_str(), last.c_str(), s.show().c_str());
  }
  for (auto &c : count) printf("%s %d\n", c.first.c_str(), c.second);
  return 0;
}

int main(int argc, char **argv) {
  for (int q = 0; q < 6; q++)
    for (int d = 0; d < 2; d++)
      for (int w = 0; w < 3; w++) pass[q][d][w] = cross(q, d, WORDS[w]);
  string mode = argc > 2 ? argv[1] : "";
  if (mode == "run") return run(atof(argv[2]), argc > 3 ? atoll(argv[3]) : LLONG_MAX);
  if (mode == "hunt" && argc > 3) return hunt(argv[2], atoll(argv[3]));
  if (mode == "check") return check(atoll(argv[2]));
  if (mode == "ends" && argc > 4) return ends(atoll(argv[2]), atoll(argv[3]), atoll(argv[4]));
  fprintf(stderr, "usage: rounds run SECONDS [FRAMES] | hunt DIR PAIRS | check STEPS | ends LO HI FRAMES\n");
  return 2;
}
