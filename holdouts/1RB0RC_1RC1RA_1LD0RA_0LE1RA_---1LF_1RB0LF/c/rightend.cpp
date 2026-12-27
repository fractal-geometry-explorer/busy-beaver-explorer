// The right end of the tape, played alone.
//
// The game of lean/Game.lean (runs of 1s on the left, segments 0^j 101 on the right) has a long middle in the two
// blank-tape runs: 8 8 8 ... on the right, 10 10 10 ... on the left.  The head always enters and leaves it in the same
// way, so one round (from the middle to the right end and back) is a map on the short list X right of the 8s:
// start with left runs 10 10 ... 10 4, t = 1 and right list 3 4 X, play until the wave comes back to the middle
// (t = 11, front segment 11, then 8 8), and drop the front 11 and the 8s.
//
// Long runs of zeros in X are counters.  When five lists, 10 rounds apart, have the same shape and the lengths of all runs
// change by the same amount each time, `jump` repeats that change until 60 zeros are left in the first run to end
// ("stage" = one jump).  `check` compares the lists with plain play.
//
//   g++ -O3 -fopenmp -o rightend rightend.cpp -lgmpxx -lgmp
//   ./rightend check   "X" ROUNDS                 jumps against plain play, every list
//   ./rightend follow  "X" STAGES EVERY           one list, exact, lengths as big integers
//   ./rightend random  RUNS STAGES KIND SEED      random lists (KIND general: numbers 2, 4, 6 and short runs of 0;
//                                                 KIND words: only words seen in the blank-tape runs)
//   ./rightend shorten RUNS TIMES HI SEED "X" ... follow X; every 4 stages give all long runs of 0 a new length 6..HI
//                                                 ("any" for X: a random list of eight numbers 0, 2, 4, 6)
//   ./rightend rare    RUNS TIMES HI SEED V "X"   as shorten, but keep one list for every word met between two counters, then
//                                                 give the counters of each of these lists new lengths V times
//   ./rightend search  SECONDS MOD LOW SPREAD SEED "X" ...   look for a halt when only runs of at least LOW zeros change, by
//                                                 multiples of MOD; goes on from the lists with words not met before
//                                                 (py/redraws.py checks the chains found this way)
//   ./rightend runout  RUNS STAGES SEED "X"       X may contain 0^s (length 100..399) and 0^b (10^6..2*10^6), drawn anew
//                                                 for each run
// X is written like  "2 0' 0^9 2 4 0^29 end"; 0' has one mark.  Lists of the two runs from blank tape after 300 rounds:
//   1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF:  "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end"
//   1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF:  "4^2 0^13 2 4 0^19 6 4 0^22 2 0 1 6^2 0 end"
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef __int128 I128;
const long END = 1L << 60;                    // the blank right of the last segment: a segment with j infinite

string str(const mpz_class& x) { return x.get_str(); }
string str(I128 x) { string s; do s += char('0' + int(x % 10)); while (x /= 10); return string(s.rbegin(), s.rend()); }

template <class I> struct Run { long j; int marks; I n; };   // n equal segments in a row

template <class I> struct RightEnd {
  vector<Run<I>> R, L;                        // both lists with the nearest entry last
  long t = 1, middle = 0;                     // nearest left run; how many 10s of the middle are used
  I rounds = 0;
  long stages = 0;
  map<string, long> *near = nullptr;          // what stood on the left when a 0 marked a 0
  vector<vector<Run<I>>> past;

  static void put(vector<Run<I>>& v, long j, int marks, const I& n) {
    if (!v.empty() && v.back().j == j && v.back().marks == marks && j != END) v.back().n += n;
    else v.push_back({j, marks, n});
  }
  void right(long j, int marks = 0) { put(R, j, marks, 1); }
  void left(long a) { put(L, a, 0, 1); }
  static void drop(vector<Run<I>>& v) { v.back().n -= 1; if (v.back().n == 0) v.pop_back(); }
  void turn(long m) {
    if (L.empty()) { middle++; t = 11; } else { t = L.back().j + 1; drop(L); }
    right(m);
  }

  bool round() {                              // false: the game stops (halt)
    L.clear(); middle = 0; left(4); t = 1; right(4); right(3); rounds += 1;
    bool B = true;
    for (;;) {
      auto& f = R.back();
      if (B && t == 11 && L.empty() && middle >= 2 && f.j == 11 && f.n == 1 && !f.marks && R.size() > 1) {
        auto& g = R[R.size() - 2];
        if (g.j == 8 && !g.marks && g.n >= 2) { R.pop_back(); R.pop_back(); return true; }
      }
      // two shortcuts for a long run of zeros: rightward it becomes 2s on the left, leftward it comes back
      if (!B && t == 2 && f.j == 0 && !f.marks && f.n >= 3) {
        I k = (f.n - 1) / 2; f.n -= 2 * k;
        long a = 10; if (L.empty()) middle++; else { a = L.back().j; drop(L); }
        left(a + 2); put(L, 2, 0, 2 * k - 1); left(0);
        continue;
      }
      if (B && t == 3 && f.j == 3 && !f.marks && !L.empty() && L.back().j == 2 && L.back().n >= 3) {
        I k = L.back().n - 1; L.back().n -= k;
        drop(R); put(R, 0, 0, k); right(3);
        continue;
      }
      long j = f.j; int marks = f.marks; drop(R);
      auto rest = [&](long k) { right(j == END ? END : j - k); };
      long u = t;
      if (B) {
        if (marks) { puts("B at a marked segment: not covered"); exit(1); }
        B = false;
        if (j == 0) t += 3;
        else if (j == 1) { left(t + 1); t = 2; }
        else if (j == 2) { left(t + 1); left(0); t = 2; }
        else { rest(3); turn(u); B = true; }
      } else if (marks == 0) {
        if (j == 0) {
          long j2 = R.back().j; int m2 = R.back().marks; drop(R);
          if (near && j2 == 0 && m2 == 0 && t > 2)
            (*near)["t " + to_string(t) + ", next left " + (L.empty() ? "10" : to_string(L.back().j))]++;
          right(j2, m2 + 1); turn(t - 1); B = true;
        }
        else if (j == 1) t += 4;
        else if (j == 2) { left(t + 2); t = 2; }
        else if (j == 3) { left(t + 2); left(0); t = 2; }
        else { rest(4); turn(u + 1); B = true; }
      } else if (marks == 1) {
        if (j == 0) { left(t); left(0); t = 2; }
        else { rest(1); turn(u - 1); B = true; }
      } else if (marks == 2) {
        if (j == 0) return false;
        left(t); left(0); t = 1; rest(1); B = true;
      } else { puts("three marks: not covered"); exit(1); }
    }
  }

  bool jump() {                               // call every 10 rounds
    auto same = [](const vector<Run<I>>& a, const vector<Run<I>>& b) {
      if (a.size() != b.size()) return false;
      for (size_t i = 0; i < a.size(); i++) if (a[i].j != b[i].j || a[i].marks != b[i].marks) return false;
      return true;
    };
    if (!past.empty() && !same(past.back(), R)) past.clear();
    if (past.size() == 5) past.erase(past.begin());
    past.push_back(R);
    if (past.size() < 5) return false;
    I k = -1;
    for (size_t i = 0; i < R.size(); i++) {
      I d = past[4][i].n - past[3][i].n;
      for (int q = 1; q < 4; q++) if (past[q][i].n - past[q - 1][i].n != d) return false;
      if (d < 0) {
        I m = (R[i].n - 60) / (-d);
        if (m <= 0) return false;
        if (k < 0 || m < k) k = m;
      }
    }
    if (k <= 0) return false;
    for (size_t i = 0; i < R.size(); i++) R[i].n += k * (past[4][i].n - past[3][i].n);
    rounds += 10 * k; stages++; past.clear();
    return true;
  }

  void load(const string& s, mt19937_64* g = nullptr) {
    vector<Run<I>> X; stringstream in(s); string w;
    while (in >> w) {
      long n = 1; size_t k = w.find('^');
      if (k != string::npos) {
        string e = w.substr(k + 1); w = w.substr(0, k);
        n = e == "s" ? 100 + (*g)() % 300 : e == "b" ? 1000000 + (*g)() % 1000000 : atol(e.c_str());
      }
      int marks = 0; while (w.back() == '\'') { marks++; w.pop_back(); }
      X.push_back({w == "end" ? END : atol(w.c_str()), marks, I(n)});
    }
    R.clear(); for (size_t i = X.size(); i-- > 0;) put(R, X[i].j, X[i].marks, X[i].n);
  }
  string show(bool brief = false) const {
    string s;
    for (size_t i = R.size(); i-- > 0;) {
      s += (R[i].j == END ? "end" : to_string(R[i].j)) + string(R[i].marks, '\'');
      if (R[i].n > 1) { string e = str(R[i].n); s += "^" + (brief && e.size() > 12 ? "[" + to_string(e.size()) + " digits]" : e); }
      s += " ";
    }
    return s;
  }
  string shape() const {                      // the numbers without lengths, a run written twice
    string s = " ";
    for (size_t i = R.size(); i-- > 0;) {
      string w = (R[i].j == END ? "end" : to_string(R[i].j)) + string(R[i].marks, '\'') + " ";
      s += R[i].n > 1 ? w + w : w;
    }
    return s;
  }
  I longest() const { I b = 0; for (auto& x : R) if (x.n > b) b = x.n; return b; }
};

const vector<string> DANGER = {" 0 1 0' ", " 6 0 2 ", " 6 0 1 "};     // looked for behind the first few numbers

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  map<string, long> near;
  if (mode == "check") {
    RightEnd<I128> a, b; a.load(argv[2]); b.load(argv[2]);
    long N = atol(argv[3]), played = 0, bad = 0;
    while (b.rounds < N) {
      if (!b.round()) { puts("halt"); return 0; }
      if (++played % 10 == 0) b.jump();
      while (a.rounds < b.rounds) if (!a.round()) { puts("halt in plain play only"); return 1; }
      bad += a.show() != b.show();
    }
    printf("rounds %s, stages %ld, lists compared %ld, different %ld\n", str(b.rounds).c_str(), b.stages, played, bad);
    return 0;
  }
  if (mode == "follow") {
    RightEnd<mpz_class> m; m.load(argv[2]); m.near = &near;
    long N = atol(argv[3]), every = atol(argv[4]), played = 0; map<string, long> seen, last;
    auto T = chrono::steady_clock::now(); bool ok = true;
    while (m.stages < N) {
      if (!(ok = m.round())) break;
      string s = m.shape();
      for (auto& p : DANGER) if (s.find(p, 6) != string::npos) { seen[p]++; last[p] = m.stages; }
      if (++played % 10 == 0 && m.jump() && m.stages % every == 0) {
        printf("stage %ld (%.0f s), rounds 10^%zu: %s\n", m.stages, chrono::duration<double>(chrono::steady_clock::now() - T).count(),
               str(m.rounds).size() - 1, m.show(true).c_str());
        fflush(stdout);
      }
    }
    printf("%s: stage %ld, rounds 10^%zu, rounds played %ld\n", ok ? "no halt" : "HALT", m.stages, str(m.rounds).size() - 1, played);
    for (auto& x : near) printf("  a 0 marks a 0 with %s: %ld\n", x.first.c_str(), x.second);
    for (auto& p : DANGER) printf("  lists with%s: %ld, last at stage %ld\n", p.c_str(), seen[p], last[p]);
    return 0;
  }
  if (mode == "search") {
    struct Node { vector<Run<I128>> list, from; long parent; int rounds; };   // `from` played for `rounds` rounds is `list`
    double seconds = atof(argv[2]); long MOD = atol(argv[3]), LOW = atol(argv[4]), SPREAD = atol(argv[5]), seed = atol(argv[6]);
    const size_t MOST = 4000000;
    deque<Node> nodes; unordered_set<size_t> words; long tries = 0, halts = 0; size_t shortest = 1 << 30; string chain;
    for (int i = 7; i < argc; i++) { RightEnd<I128> m; m.load(argv[i]); nodes.push_back({m.R, {}, -1, 0}); }
    auto T = chrono::steady_clock::now();
    auto elapsed = [&] { return chrono::duration<double>(chrono::steady_clock::now() - T).count(); };
    auto text = [](const vector<Run<I128>>& R) { RightEnd<I128> m; m.R = R; return m.show(); };
    #pragma omp parallel
    {
      static atomic<int> number{0}; mt19937_64 g(seed * 1000 + number++);
      while (elapsed() < seconds) {
        vector<pair<long, vector<Run<I128>>>> batch; vector<pair<size_t, Node>> fresh; vector<pair<long, string>> found;
        #pragma omp critical
        for (int q = 0; q < 32; q++) {        // half of them among the newest lists
          size_t recent = min<size_t>(nodes.size(), 20000);
          size_t i = g() % 2 ? g() % nodes.size() : nodes.size() - 1 - g() % recent;
          batch.push_back({long(i), nodes[i].list});
        }
        for (auto& b : batch) {
          RightEnd<I128> m; m.R = b.second;
          for (auto& x : m.R) if (x.j == 0 && !x.marks && x.n >= LOW) x.n = LOW + long((x.n - LOW) % MOD) + MOD * long(g() % SPREAD);
          auto from = m.R; unordered_set<size_t> mine;
          for (int played = 1; m.stages < 8 && played < 600 + 12 * (MOD + LOW); played++) {
            if (!m.round()) { found.push_back({b.first, "new lengths " + text(from) + "\nhalt in round " + str(m.rounds)}); break; }
            if (played % 5 == 1) {
              const size_t START = 1469598103934665603ull; size_t h = START; bool any = false;
              auto word = [&] { if (any && mine.insert(h).second) fresh.push_back({h, {m.R, from, b.first, played}}); any = true; h = START; };
              for (size_t i = m.R.size(); i-- > 0;) {
                auto& x = m.R[i];
                if (x.j == 0 && !x.marks && x.n >= 6) word();
                else h = (h ^ size_t(x.j * 7 + x.marks + long(x.n) * 1000003)) * 1099511628211ull;
              }
              word();
            }
            if (played % 10 == 0) m.jump();
          }
        }
        #pragma omp critical
        {
          tries += batch.size();
          for (auto& f : fresh) if (nodes.size() < MOST && words.insert(f.first).second) nodes.push_back(move(f.second));
          for (auto& f : found) {
            halts++; vector<long> path; for (long i = f.first; i >= 0; i = nodes[i].parent) path.push_back(i);
            if (path.size() >= shortest) continue;
            shortest = path.size(); chain = "start " + text(nodes[path.back()].list) + "\n";
            for (size_t k = path.size() - 1; k-- > 0;)
              chain += "new lengths " + text(nodes[path[k]].from) + "\nplay " + to_string(nodes[path[k]].rounds) + " rounds\n";
            chain += f.second + "\n";
          }
        }
      }
    }
    printf("search: tries %ld, words %zu, halts %ld\n%s", tries, words.size(), halts, chain.c_str());
    return 0;
  }
  if (mode == "rare") {                       // every rare word gets the same weight
    long runs = atol(argv[2]), len = atol(argv[3]), seed = atol(argv[5]), V = atol(argv[6]), halts = 0;
    double hi = atof(argv[4]); vector<string> starts(argv + 7, argv + argc); vector<string> examples;
    typedef vector<Run<I128>> List;
    auto redraw = [&](RightEnd<I128>& m, mt19937_64& g) {
      for (auto& x : m.R) if (x.j == 0 && !x.marks && x.n >= 6) x.n = long(6 * exp((g() % 1000000) / 1e6 * log(hi / 6))) + g() % 3;
      m.past.clear();
    };
    map<string, List> all;
    #pragma omp parallel for schedule(dynamic, 1)
    for (long r = 0; r < runs; r++) {
      mt19937_64 g(r * 7919 + seed); RightEnd<I128> m; map<string, List> mine; bool ok = true;
      m.load(starts[r % starts.size()]);
      for (long k = 0; k < len && ok; k++) {
        long s0 = m.stages;
        for (long played = 1; m.stages < s0 + 3 && played < 600; played++) {
          if (!(ok = m.round())) break;
          if (played % 5 == 1) {
            string w; bool any = false;
            for (size_t i = m.R.size(); i-- > 0;) {
              auto& x = m.R[i];
              if (x.j == 0 && !x.marks && x.n >= 6) { if (any) mine.emplace(w, m.R); w = ""; any = true; }
              else w += to_string(x.j) + string(x.marks, '\'') + "^" + str(x.n) + " ";
            }
            if (any) mine.emplace(w, m.R);
          }
          if (played % 10 == 0) m.jump();
        }
        redraw(m, g);
      }
      #pragma omp critical
      for (auto& x : mine) all.insert(x);
    }
    vector<List> lists; for (auto& x : all) lists.push_back(x.second);
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t a = 0; a < lists.size(); a++) {
      mt19937_64 g(a * 31 + seed);
      for (long q = 0; q < V; q++) {
        RightEnd<I128> m; m.R = lists[a]; redraw(m, g); string at = m.show();
        for (int played = 1; played <= 700 && m.stages < 5; played++) {
          if (!m.round()) {
            #pragma omp critical
            { halts++; if (examples.size() < 5) examples.push_back(at); }
            break;
          }
          if (played % 10 == 0) m.jump();
        }
      }
    }
    printf("rare: words %zu, lists tried %ld, halts %ld\n", lists.size(), long(lists.size()) * V, halts);
    for (auto& s : examples) printf("  halts from %s\n", s.c_str());
    return 0;
  }
  if (mode != "random" && mode != "shorten" && mode != "runout") { puts("modes: check follow random shorten rare search runout"); return 1; }

  long runs = atol(argv[2]), len = atol(argv[3]), halts = 0, stages = 0, seen = 0, dead = 0; vector<string> examples;
  I128 limit = 1; for (int i = 0; i < 36; i++) limit *= 10;
  string kind = argv[4]; double hi = atof(argv[4]); long seed = atol(argv[mode == "runout" ? 4 : 5]);
  vector<string> starts(argv + (mode == "runout" ? 5 : 6), argv + argc);
  const vector<string> W = {"2 4", "4 0 2 4", "2", "2 0 2 4", "4", "4 4", "2 2", "6 4", "2 4 2", "4 2 4", "2 4 0 2", "2 4 0 4"};
  const vector<string> E = {"4 0 end", "2 0 end", "0 end", "4 2 1' 0 end", "2 0 2 0 1 0 end", "2 6 0 end"};
  #pragma omp parallel for schedule(dynamic, 1)
  for (long r = 0; r < runs; r++) {
    mt19937_64 g(r * 7919 + seed); RightEnd<I128> m; string X, at; bool ok = true; long mine = 0, pre = 0;
    auto zeros = [&](long n) { return n ? " 0^" + to_string(n) + " " : string(" "); };
    if (mode == "random") {
      bool general = kind == "general"; int k = 1 + g() % (general ? 6 : 5);
      X = "4^2" + zeros(4 + g() % (general ? 12 : 40));
      for (int i = 0; i < k; i++)
        if (general) { X += to_string(2 + 2 * (g() % 3)); long z = g() % 12; if (g() % 3 == 0) z = g() % 3; X += zeros(z); }
        else { X += W[g() % W.size()]; X += zeros(4 + g() % 40); }
      X += general ? string("end") : E[g() % E.size()];
    } else X = starts[r % starts.size()];
    if (X == "any") { X = "4^2 0^14 "; for (int i = 0; i < 8; i++) X += to_string(2 * (g() % 4)) + " "; X += "end"; }
    m.load(X, &g); at = m.show(); map<string, long> left; if (mode == "shorten") m.near = &left;
    if (mode != "shorten") {
      long played = 0;
      while (m.stages < len && played < 400 * len + 20000) {
        if (!(ok = m.round())) break;
        if (++played % 10 == 0 && m.jump() && m.longest() > limit) break;
      }
    } else for (long k = 0; k < len && ok; k++) {
      long s0 = m.stages;
      for (long played = 1; m.stages < s0 + 4 && played <= 800; played++) {
        if (!(ok = m.round())) break;
        if (played % 10 == 0) m.jump();
      }
      if (!ok) break;
      string s = m.shape(); bool d = false; for (auto& p : DANGER) d |= s.find(p, 8) != string::npos; mine += d; pre += s.find(DANGER[0], 8) != string::npos;
      for (auto& x : m.R) if (x.j == 0 && !x.marks && x.n >= 8) x.n = long(6 * exp((g() % 1000000) / 1e6 * log(hi / 6))) + g() % 3;
      m.past.clear(); at = m.show(); if (k == 1) left.clear();     // the first two spells do not count
    }
    #pragma omp critical
    { stages += m.stages; seen += mine; for (auto& x : left) near[x.first] += x.second; dead += pre; if (!ok) { halts++; if (examples.size() < 5) examples.push_back(at); } }
  }
  printf("%s: runs %ld, stages %ld, halts %ld", mode.c_str(), runs, stages, halts);
  if (mode == "shorten") printf(", new lengths drawn up to %ld times, 6 0 2 or 6 0 1 or 0 1 0' in the list then %ld times, 0 1 0' %ld times", runs * len, seen, dead);
  puts("");
  for (auto& x : near) printf("  a 0 marks a 0 with %s: %ld\n", x.first.c_str(), x.second);
  for (auto& s : examples) printf("  halts from %s\n", s.c_str());
}
