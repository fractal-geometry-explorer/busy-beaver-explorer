// Screen for tools/py/shield_exit.py: for which machines does the closed set with exits close, and does the run stay away from the exits?
// The abstraction is the one of the Python program (see there), with the near end on the right after an exchange of the sides for END = L.
// For each machine on standard input, each end of the tape, each period seen there and each setting of a ladder: find the regular words and
// the turns between steps START and STOP, build the closed set, then follow the run to CHECK steps and look every situation up.
// One line per machine and end with the best outcome:
//   CLOSED      closed without a halt outside the exits, and the run comes to no exit up to CHECK (exits 0: the machine never halts)
//   RUN-EXITS   closed, but the run itself comes to an exit after START
//   HALT        the set reaches a halt that is not at an exit, for every setting
//   BIG         more than MAXSET situations or a near word that is too long, for at least one setting, and no better outcome
//   NO-STRETCH  the head turns near the end without a regular stretch within J cells; NO-WORDS: no regular words there; FAR: too few turns
//     g++ -O2 -std=c++17 -o shield_screen shield_screen.cpp && ./shield_screen CHECK MAXSET [START:STOP ...] < machines.txt
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

const int LONG = 150;

struct Machine {
  int write[6][2], move[6][2], next[6][2];  // move is +1 towards the near end; next is -1 at a halt
  Machine(const string &text, char end) {
    for (int s = 0; s < 6; s++)
      for (int b = 0; b < 2; b++) {
        const char *q = &text[7 * s + 3 * b];
        write[s][b] = q[0] == '1', move[s][b] = q[1] == end ? 1 : -1, next[s][b] = q[0] == '-' ? -1 : q[2] - 'A';
      }
  }
};

struct Run {
  const Machine &m;
  vector<char> t;
  long x, end, n = 0;
  int s = 0;
  Run(const Machine &m) : m(m), t(1 << 16, 0), x(1 << 15), end(x - 1) {}
  void room() {
    if (x < 1000 || x > (long)t.size() - 1000) {
      size_t k = t.size();
      vector<char> u(3 * k, 0);
      copy(t.begin(), t.end(), u.begin() + k);
      t.swap(u), x += k, end += k;
    }
  }
  bool step() {
    int b = t[x], d = m.move[s][b], w = m.write[s][b], k = m.next[s][b];
    if (k < 0) return false;
    t[x] = w;
    if (w && x > end) end = x;
    else if (!w && x == end) while (end > 0 && !t[end]) end--;
    x += d, s = k, n++;
    if (x < 1000 || x > (long)t.size() - 1000) room();
    return true;
  }
};

struct Setting { int p, kf, kn, rmin, cap, j; long start, stop; };

static string cells(const vector<char> &t, long from, long to, int step) {  // from inclusive, to exclusive
  string r;
  for (long i = from; i != to; i += step) r += char('0' + t[i]);
  return r;
}

struct Screen {
  Setting a;
  set<string> farWords, nearWords, fillers;
  bool limited = false;
  // states of the automata: far = last KF cells, count, filler ("~" when unknown); near = kind and word
  struct Far { string w; int c; string j; };
  struct Near { char kind; string w; };
  vector<Far> fars;
  vector<Near> nears;
  unordered_map<string, int> farId, nearId;
  vector<array<int, 2>> farNext, nearNext;

  int far(const Far &q) {
    string k = q.w + "," + to_string(q.c) + "," + q.j;
    auto [it, fresh] = farId.emplace(k, fars.size());
    if (fresh) fars.push_back(q), farNext.push_back({-1, -1});
    return it->second;
  }
  int near(const Near &q) {
    auto [it, fresh] = nearId.emplace(q.kind + q.w, nears.size());
    if (fresh) nears.push_back(q), nearNext.push_back({-1, -1});
    return it->second;
  }
  static string tail(const string &w, size_t k) { return w.size() > k ? w.substr(w.size() - k) : w; }
  int farStep(int id, int b) {
    if (farNext[id][b] >= 0) return farNext[id][b];
    Far q = fars[id];
    char ch = '0' + b;
    Far r;
    string wb = q.w + ch;
    if (q.w[q.w.size() - a.p] == ch && farWords.count(tail(q.w, a.p))) r.c = min(a.cap, q.c + 1);
    else r.c = farWords.count(tail(wb, a.p)) ? 0 : -1;
    if (r.c == a.cap) r.j = "";
    else if (q.c == a.cap) r.j = string(1, ch);
    else r.j = q.j != "~" && (int)q.j.size() < a.j ? q.j + ch : "~";
    if (limited && r.j != "~" && !r.j.empty() && !fillers.count(r.j)) r.j = "~";
    r.w = tail(wb, a.kf);
    int k = far(r);
    return farNext[id][b] = k;
  }
  int nearStep(int id, int b) {
    if (nearNext[id][b] >= 0) return nearNext[id][b];
    Near q = nears[id], r;
    char ch = '0' + b;
    if (q.kind == 'b') r = {'b', tail(q.w + ch, a.kn)};
    else if (q.kind == 'n') r = q;
    else {
      string w = q.w + ch;
      if (w == "0") r = {'w', ""};
      else {
        bool reg = (int)w.size() >= a.rmin && nearWords.count(tail(w, a.p));
        for (int i = 1; reg && i <= a.rmin - a.p; i++) reg = w[w.size() - i] == w[w.size() - i - a.p];
        if (reg) r = {'b', tail(w, a.kn)};
        else if ((int)w.size() < LONG) r = {'w', w};
        else r = {'n', ""};
      }
    }
    int k = near(r);
    return nearNext[id][b] = k;
  }
  void reset() {
    fars.clear(), nears.clear(), farId.clear(), nearId.clear(), farNext.clear(), nearNext.clear();
    far({string(a.kf, '0'), -1, "~"}), near({'w', ""});
  }

  void rotations(set<string> &to, const string &w) {
    if (w.find('1') == string::npos) return;
    for (size_t i = 0; i < w.size(); i++) to.insert(w.substr(i) + w.substr(0, i));
  }
  void findWords(const Machine &m) {
    Run r(m);
    while (r.n < a.stop) {
      if (r.n >= a.start) {
        long x = r.x;
        const auto &t = r.t;
        if (r.end - x < 60)
          for (int j = 0; j < 40; j += 3) {
            long y = x - 1 - j;
            int i = 0;
            while (i < 40 && t[y - i] == t[y - i - a.p]) i++;
            if (i == 40) { rotations(farWords, cells(t, y - a.p + 1, y + 1, 1)); break; }
          }
        if (r.n % 50 == 0 && r.end - x > 200 && r.end - x < 230) {
          long y = x + 60;
          int i = 0;
          while (i < 40 && t[y + i] == t[y + i + a.p]) i++;
          if (i == 40) rotations(nearWords, cells(t, y + a.p, y, -1));
        }
      }
      if (!r.step()) return;
    }
  }

  // turns by (state, symbol, filler, near word)
  unordered_set<string> turns;
  static string turnKey(int s, int b, const string &j, const string &w) { return string(1, char('A' + s)) + char('0' + b) + j + "," + w; }
  string situation(const Run &r) {
    long span = a.j + a.cap + 4 * a.p, last = max(r.end, r.x);
    return string(1, char('A' + r.s)) + string(&r.t[r.x - span], last + 1 - (r.x - span)) + char(2) + to_string(last - r.x);
  }
  // 0 not a short near word, 1 short with its filler in key, 2 short without a stretch behind
  int shortEnd(const Run &r, string &key) {
    int q = 0;
    for (long i = r.end; i > r.x; i--) q = nearStep(q, r.t[i]);
    if (nears[q].kind != 'w') return 0;
    long span = a.j + a.cap + 4 * a.p;
    int f = 0;
    for (long i = r.x - span; i < r.x; i++) f = farStep(f, r.t[i]);
    if (fars[f].j == "~") return 2;
    key = turnKey(r.s, r.t[r.x], fars[f].j, nears[q].w);
    return 1;
  }
  bool findTurns(const Machine &m) {
    Run r(m);
    unordered_set<string> seen;
    set<string> found;
    while (r.n < a.stop) {
      if (r.n >= a.start && r.end - r.x < LONG && seen.insert(situation(r)).second) {
        if (seen.size() > 400000) return false;
        string key;
        int k = shortEnd(r, key);
        if (k == 2) return false;
        if (k == 1) turns.insert(key), found.insert(key.substr(2, key.find(',') - 2));
      }
      if (!r.step()) return false;
    }
    for (auto &f : found)
      for (size_t i = 0; i <= f.size(); i++) fillers.insert(f.substr(0, i));
    limited = true;
    return true;
  }

  size_t situations = 0, exits = 0;
  // 0 closed, 1 a halt outside the exits, 2 too big
  int closure(const Machine &m, size_t maxSet) {
    reset();
    vector<vector<pair<int, int>>> pred[2], wait[2];
    vector<array<char, 2>> pushed[2];
    unordered_set<uint64_t> seen;
    unordered_set<uint64_t> doneKeys;
    deque<uint64_t> todo;
    bool halt = false, big = false;
    exits = 0;
    auto grow = [&](int side, size_t k) {
      if (pred[side].size() < k) pred[side].resize(k), wait[side].resize(k), pushed[side].resize(k, array<char, 2>{0, 0});
    };
    grow(0, 1), grow(1, 1);
    auto add = [&](int s, int b, int f, int q) {
      uint64_t c = ((((uint64_t)s * 2 + b) << 28 | f) << 28) | q;
      if (!seen.insert(c).second) return;
      if (nears[q].kind == 'n') { big = true; return; }
      if (nears[q].kind == 'w' && (fars[f].j == "~" || !turns.count(turnKey(s, b, fars[f].j, nears[q].w)))) exits++;
      else if (m.next[s][b] < 0) halt = true;
      else todo.push_back(c);
    };
    auto push = [&](int side, int q, int b) {
      int r = side == 0 ? farStep(q, b) : nearStep(q, b);
      grow(side, max(q, r) + 1);
      if (!pushed[side][q][b]) {
        pushed[side][q][b] = 1;
        pred[side][r].push_back({q, b});
        auto list = wait[side][r];
        for (auto [s, other] : list) side == 0 ? add(s, b, q, other) : add(s, b, other, q);
      }
      return r;
    };
    Run r(m);
    while (r.n < a.start)
      if (!r.step()) return 1;
    long lo = 0;
    while (!r.t[lo] && lo != r.x) lo++;
    int f = push(0, 0, 0), q = push(1, 0, 0);
    for (long i = lo; i < r.x; i++) f = push(0, f, r.t[i]);
    for (long i = max(r.end, r.x); i > r.x; i--) q = push(1, q, r.t[i]);
    add(r.s, r.t[r.x], f, q);
    while (!todo.empty() && !halt && !big) {
      uint64_t c = todo.front();
      todo.pop_front();
      int q = c & ((1 << 28) - 1), f = c >> 28 & ((1 << 28) - 1), sb = c >> 56, s = sb / 2, b = sb % 2;
      int side = m.move[s][b] == 1 ? 1 : 0, n = m.next[s][b];
      int moved = push(1 - side, side == 1 ? f : q, m.write[s][b]), popped = side == 1 ? q : f;
      if (!doneKeys.insert((((uint64_t)side * 8 + n) << 28 | popped) << 28 | moved).second) continue;
      grow(side, popped + 1);
      wait[side][popped].push_back({n, moved});
      auto list = pred[side][popped];
      for (auto [z, y] : list) side == 0 ? add(n, y, z, moved) : add(n, y, moved, z);
      if (seen.size() > maxSet) big = true;
    }
    situations = seen.size();
    return halt ? 1 : big ? 2 : 0;
  }

  // steps at which the run is at an exit after START: first and number
  pair<long, long> check(const Machine &m, long until) {
    Run r(m);
    unordered_map<string, bool> known;
    long first = -1, count = 0;
    while (r.n < until) {
      if (r.n >= a.start && r.end - r.x < LONG) {
        string k = situation(r);
        auto it = known.find(k);
        bool bad;
        if (it != known.end()) bad = it->second;
        else {
          string key;
          int e = shortEnd(r, key);
          bad = e == 2 || (e == 1 && !turns.count(key));
          if (known.size() < 3000000) known[k] = bad;
        }
        if (bad) {
          if (first < 0) first = r.n;
          if (++count >= 1) return {first, count};
        }
      }
      if (!r.step()) return {r.n, -1};
    }
    return {first, count};
  }
};

// minimal periods of the 40 cells near the end: how often each is seen
static vector<int> periods(const Machine &m, long start, long stop) {
  map<int, long> hits;
  Run r(m);
  long all = 0;
  while (r.n < stop && r.step())
    if (r.n >= start && r.end - r.x < 60 && r.n % 7 == 0) {
      int best = 0;
      for (int j = 0; j < 40 && !best; j += 3)
        for (int p = 1; p <= 24 && !best; p++) {
          long y = r.x - 1 - j;
          int i = 0;
          bool one = false;
          while (i < 40 && r.t[y - i] == r.t[y - i - p]) one |= r.t[y - i], i++;
          if (i == 40 && one) best = p;
        }
      all++, hits[best]++;
    }
  vector<int> v;
  int l = 1;
  for (auto [p, c] : hits)
    if (p && c * 50 > all) {
      v.push_back(p);
      int g = p, h = l;
      while (h) { int z = g % h; g = h, h = z; }
      l = l / g * p;
      if (l > 48) l = 48 * 5040;
    }
  if (l <= 48 && !v.empty() && l != v.back()) v.push_back(l);
  return v;
}

int main(int argc, char **argv) {
  long until = atof(argv[1]);
  size_t maxSet = atof(argv[2]);
  vector<pair<long, long>> windows;
  for (int i = 3; i < argc; i++) windows.push_back({atof(argv[i]), atof(strchr(argv[i], ':') + 1)});
  if (windows.empty()) windows = {{20000, 200000}, {300000, 3000000}, {3000000, 20000000}};
  string text;
  while (cin >> text)
    for (char end : {'L', 'R'}) {
      Machine m(text, end);
      int rank = 9;
      string best = "NO-WORDS";
      for (auto [start, stop] : windows) {
        for (int p : periods(m, start, stop)) {
          Screen base;
          bool ok = false;
          for (int cap : {16, 32}) {
            for (int j : {40, 90, 160}) {
              base = Screen();
              base.a = {p, max(p, 5), 4, max(24, 3 * p), max(cap, p), j, start, stop};
              base.findWords(m);
              base.reset();
              if ((ok = base.findTurns(m))) break;
            }
            if (!ok) {
              if (rank > 7) rank = 7, best = "NO-STRETCH p " + to_string(p);
              break;
            }
            if (base.turns.size() < 10) {
              if (rank > 8) rank = 8, best = "FAR p " + to_string(p);
              break;
            }
            for (int k : {4, 6, 8, 11, 14}) {
              Screen s = base;
              s.a.kn = k, s.a.kf = max(k, p);
              int e = s.closure(m, maxSet);
              char line[300];
              snprintf(line, sizeof line, "p %d kf %d kn %d rmin %d cap %d j %d start %ld stop %ld turns %zu situations %zu exits %zu automata %zu %zu", p,
                       s.a.kf, k, s.a.rmin, s.a.cap, s.a.j, start, stop, s.turns.size(), s.situations, s.exits, s.fars.size(), s.nears.size());
              if (e == 1 && rank > 5) rank = 5, best = string("HALT ") + line;
              if (e == 2) {
                if (rank > 6 || rank == 5) rank = 4, best = string("BIG ") + line;
                break;
              }
              if (e == 0) {
                auto [first, count] = s.check(m, until);
                if (count == 0) {
                  rank = 1, best = string("CLOSED ") + line;
                  goto next;
                }
                if (rank > 2) rank = 2, best = string("RUN-EXITS ") + line + " first " + to_string(first);
                break;
              }
            }
          }
        }
      }
    next:
      printf("%s %c %s\n", text.c_str(), end, best.c_str());
      fflush(stdout);
    }
}
