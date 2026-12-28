// Block-length simulator for 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC.
//
// The tape is held as two stacks of blocks (word 0, 1 or 10, and a count), nearest the head last.  Three speedups:
//   - a block is crossed at once when the head leaves one copy of its word in the state it came in with;
//   - when the last turns repeat with constant changes of the counts, the repetition is applied many times, but only
//     while every shrinking count stays larger than the number of blocks the cycle touches;
//   - whole frames `L (10)^p D> 0 (10)^r R` go to the next frame by the rules proved in Lean, where they apply (by_rule).
// `check` compares the frames with the plain machine, cell for cell.
//
//   g++ -O2 -std=c++17 -o rounds rounds.cpp
//   ./rounds run SECONDS [FRAMES]    from blank tape; prints the frame reached, or HALT / FOREVER
//   ./rounds hunt DIR PAIRS          the same up to a tape with PAIRS pairs, saving its state in DIR every 5 minutes
//   ./rounds check STEPS             the frames against the plain machine for STEPS steps
//   ./rounds odds P N FACTOR SEED    N tapes (10)^p D> 0 (10)^11, P <= p < 2P, until they have FACTOR*P pairs: how many end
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

  // The tape of a frame as numbers, as in lean/GoRun.lean.  A left run has the separator above it as a code: 0 for `0`, c for
  // 1^(2c-1).  `right` holds the separators and runs behind the run of r pairs, nearest last.
  struct Right { bool one; ll n; };
  static ll code_of(const Block &b) { return b.w == ZERO ? (b.n == 1 ? 0 : -1) : b.w == ONE && b.n % 2 ? (b.n + 1) / 2 : -1; }

  // The frame's successor by the rules proved in lean/GoProof.lean, if they cover it.
  bool by_rule() {
    if (R.size() % 2 || (!L.empty() && L.size() % 2 == 0)) return false;
    for (size_t i = 0; i < R.size(); i++)
      if (i % 2 ? R[i].n != 1 || R[i].w == PAIR : R[i].w != PAIR) return false;
    for (size_t i = 0; i < L.size(); i++)
      if (i % 2 ? code_of(L[i]) < 0 : L[i].w != PAIR) return false;
    vector<ll> code, left;  // code[i] is the separator below left[i]
    for (size_t i = 0; i < L.size(); i += 2) {
      code.push_back(i ? code_of(L[i - 1]) : 0);
      left.push_back(L[i].n);
    }
    vector<Right> behind;
    for (size_t i = 0; i + 2 < R.size(); i += 2) behind.push_back({R[i + 1].w == ONE, R[i].n});
    ll r = R[R.size() - 2].n;
    if (left.empty() ? !carry(code, left, behind, r, 0, r) : !cycles(code, left, behind, r)) return false;
    L.clear();
    for (size_t i = 0; i < left.size(); i++) {
      if (i) L.push_back(code[i] ? Block{ONE, 2 * code[i] - 1} : Block{ZERO, 1});
      L.push_back({PAIR, left[i]});
    }
    R.clear();
    for (const Right &x : behind) {
      R.push_back({PAIR, x.n});
      R.push_back({x.one ? ONE : ZERO, 1});
    }
    R.push_back({PAIR, r});
    R.push_back({ZERO, 1});
    turns.clear();
    return true;
  }

  // All inner cycles at once, until one of the runs is used up.
  static bool cycles(vector<ll> &code, vector<ll> &left, vector<Right> &behind, ll &r) {
    ll p = left.back(), m = 2;
    if (p < 2 || r < 1) return false;
    p -= 2;
    r -= 1;
    for (;;) {
      ll t = std::min(p, r) / 2;
      p -= 2 * t;
      r -= 2 * t;
      m += 4 * t;
      if (r >= 2) {  // the left run is used up
        ll c = code.back();
        if (c == 0 && p == 1 && r < 3) return false;
        if (c == 0) behind.push_back({p == 0, r - 1 - p}), r = m + 2 + 2 * p;
        else behind.push_back({p == 1, r - p}), r = m + c + 2 * p;
        left.pop_back();
        code.pop_back();
        return true;
      }
      if (behind.empty()) {
        if (p < 2) return false;
        left.back() = p - 1;
        r = r ? m + 7 : m + 4;
        return true;
      }
      Right a = behind.back();
      if (a.one && r == 0) {
        if (p < 2 || a.n < 4) return false;
        left.back() = p - 1;
        behind.pop_back();
        return carry(code, left, behind, a.n - 1, m + 3, r);
      }
      if (behind.size() == 1) {
        if (p < 4) return false;
        behind.clear();
        if (!a.one && r) {
          p -= 2;
          m += 4;
          r = a.n + 2;
          continue;
        }
        left.back() = a.one ? p - 3 : p - 2;
        r = m + a.n + (a.one ? 8 : 6);
        return true;
      }
      Right b = behind[behind.size() - 2];
      if (b.n < 3 || p < 5) return false;
      behind.resize(behind.size() - 2);
      static const int less_p[8] = {3, 2, 0, 0, 1, 2, 4, 3}, more_m[8] = {6, 4, 0, 0, 5, 7, 8, 6}, less_r[8] = {2, 1, 0, 0, 2, 3, 2, 1};
      int k = 4 * (int)r + 2 * a.one + b.one;
      p -= less_p[k];
      m += a.n + more_m[k];
      r = b.n - less_r[k];
    }
  }

  // The head is just after a run of k pairs on the left, with the separator `below` under it: the runs on the right are carried over.
  static bool carry(vector<ll> &code, vector<ll> &left, vector<Right> &behind, ll k, ll below, ll &r) {
    if (k < 3) return false;
    for (const Right &x : behind) if (x.n < 7) return false;
    ll ones = 0;
    auto put = [&](ll n, ll next) { left.push_back(n), code.push_back(below), below = next; };
    for (; !behind.empty(); behind.pop_back()) {
      auto [one, s] = behind.back();
      if (!ones && !one) ones = s + 1;
      else if (!ones) put(k + 1, 0), k = s - 1;
      else {
        put(k - 1, 1);
        if (one) put(ones + 3, 0), k = s - 3, ones = 0;
        else k = ones + 2, ones = s - 1;
      }
    }
    put(ones ? k + ones + 1 : k - 1, 0);
    r = 11;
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

static int odds(ll least, int n, ll factor, int seed) {
  std::mt19937_64 g(seed);
  std::map<string, int> count, last;
  ll frames = 0;
  for (int i = 0; i < n; i++) {
    Sim s;
    s.state = 3;
    s.L = {{PAIR, least + (ll)(g() % least)}};
    s.R = {{PAIR, 11}, {ZERO, 1}};
    ll pairs = 0;
    while (s.next_frame() && (pairs = s.pairs()) <= factor * least && s.frames <= 100 * least + 100000);
    frames += s.frames;
    count[ended(s)]++;
    if (s.halt || s.forever) last[ended(s) + (" at " + std::to_string(pairs))]++;
  }
  for (auto &c : count) printf("%s %d\n", c.first.c_str(), c.second);
  printf("%zu different ends, %lld frames\n", last.size(), frames);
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
  if (mode == "odds" && argc > 5) return odds(atoll(argv[2]), atoi(argv[3]), atoll(argv[4]), atoi(argv[5]));
  fprintf(stderr, "usage: rounds run SECONDS [FRAMES] | hunt DIR PAIRS | check STEPS | ends LO HI FRAMES | odds P N FACTOR SEED\n");
  return 2;
}
