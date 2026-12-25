// Search for a finite automaton that proves non-halting of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (trip map, STACK.md).
// Wanted: a set S of words with 2 1 3 in S, every word of S has its next word in S, no word of S halts.
// S = A n I_K, where I_K = words whose K-neighbourhoods all occur in the first 60,000 trips (grams.txt) and A is learned
// by state merging from negatives (words that halt or leave I_K within a few hundred trips) and implications
// (w in S => trip(w) in S). Each round adds the shortest failures of the current guess. No failure = a proof candidate.
//   g++ -O3 -std=c++17 -pthread -o learn learn.cpp ;  ./learn SECONDS "K seed many chain shallow [start]" ...
// One thread per setting. Resumes from and writes to $LR_CKPT (or the current directory).
#define main trips_main
#include "trips.cpp"
#undef main
#include <algorithm>
#include <array>
#include <chrono>
#include <csignal>
#include <cstring>
#include <fstream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
typedef std::vector<int> VI;
const int A = 8, PMAX = 12;  // entries 0..7
static string dir = ".";
static std::atomic<bool> stopAll(false);
static double T0;
static double now() { return std::chrono::duration<double>(std::chrono::system_clock::now().time_since_epoch()).count(); }

struct Dfa { std::vector<std::array<int, A>> t; std::vector<char> acc; };  // total, start 0

// ---- merging ------------------------------------------------------------------------------------------------------
struct Merger {
  struct Node { std::array<int, A> t; signed char l; int dep; };
  struct Log { int k, i, a, v; };
  std::vector<Node> g; VI uf; std::vector<VI> out, in, mem; std::vector<Log> lg;
  int f(int x) const { while (uf[x] != x) x = uf[x]; return x; }
  int add(const string &w) {
    int x = 0;
    for (char ch : w) {
      int a = ch - '0';
      if (g[x].t[a] < 0) { Node e; e.t.fill(-1); e.l = 0; e.dep = g[x].dep + 1; g[x].t[a] = g.size(); g.push_back(e); }
      x = g[x].t[a];
    }
    return x;
  }
  bool label(int r, int l) {
    VI st{r};
    while (!st.empty()) {
      r = f(st.back()); st.pop_back();
      if (g[r].l == l) continue;
      if (g[r].l) return false;
      lg.push_back({0, r, 0, 0}); g[r].l = l;
      for (int m : mem[r]) for (int y : (l > 0 ? out : in)[m]) st.push_back(y);
    }
    return true;
  }
  bool merge(int r, int b, int &sc) {
    r = f(r); b = f(b);
    if (r == b) return true;
    if (g[r].l && g[b].l) { if (g[r].l != g[b].l) return false; sc++; }
    else if (g[r].l) { if (!label(b, g[r].l)) return false; }
    else if (g[b].l) { if (!label(r, g[b].l)) return false; }
    lg.push_back({1, b, 0, b}); uf[b] = r;
    lg.push_back({3, r, 0, (int)mem[r].size()}); mem[r].insert(mem[r].end(), mem[b].begin(), mem[b].end());
    for (int a = 0; a < A; a++) {
      int y = g[b].t[a]; if (y < 0) continue;
      int q = f(r), x = g[q].t[a];
      if (x < 0) { lg.push_back({2, q, a, -1}); g[q].t[a] = y; }
      else if (!merge(x, y, sc)) return false;
    }
    return true;
  }
  void undo() {
    while (!lg.empty()) {
      Log l = lg.back(); lg.pop_back();
      if (l.k == 0) g[l.i].l = l.v; else if (l.k == 1) uf[l.i] = l.v;
      else if (l.k == 2) g[l.i].t[l.a] = l.v; else mem[l.i].resize(l.v);
    }
  }
  // returns false on contradiction (start word cannot be accepted)
  bool run(const std::vector<string> &pos0, const std::set<string> &neg, const std::map<string, string> &imp, bool shallow, Dfa &D) {
    Node e; e.t.fill(-1); e.l = 0; e.dep = 0; g.assign(1, e);
    std::vector<std::pair<int, int>> im; VI ne;
    VI po; for (auto &w : pos0) po.push_back(add(w));
    for (auto &w : neg) ne.push_back(add(w));
    for (auto &w : imp) { int x = add(w.first); im.push_back({x, add(w.second)}); }
    size_t n = g.size(); uf.resize(n); out.assign(n, {}); in.assign(n, {}); mem.resize(n);
    for (size_t i = 0; i < n; i++) uf[i] = i, mem[i] = {(int)i};
    for (auto &q : im) out[q.first].push_back(q.second), in[q.second].push_back(q.first);
    for (int p : po) if (!label(p, 1)) return false;
    for (int x : ne) if (!label(x, -1)) return false;
    lg.clear();
    VI red{0}, mark(n, 0); int ep = 0;
    std::unordered_set<unsigned long long> no;  // pairs that cannot merge; stays true as the partition gets coarser
    while (!stopAll) {
      ep++; for (int r : red) mark[r] = ep;
      VI blue;
      for (int r : red) for (int a = 0; a < A; a++) { int y = g[r].t[a]; if (y < 0) continue; y = f(y); if (mark[y] != ep) mark[y] = ep, blue.push_back(y); }
      if (blue.empty()) break;
      if (shallow) { int b = *std::min_element(blue.begin(), blue.end(), [&](int x, int y) { return std::make_pair(g[x].dep, x) < std::make_pair(g[y].dep, y); }); blue = {b}; }
      int bs = -1, br = 0, bb = 0, prom = -1;
      for (int b : blue) {
        bool any = false;
        for (int r : red) {
          unsigned long long key = (unsigned long long)r << 32 | (unsigned)b;
          if (no.count(key)) continue;
          int sc = 0; bool ok = merge(r, b, sc); undo();
          if (!ok) { no.insert(key); continue; }
          any = true; if (sc > bs) bs = sc, br = r, bb = b;
        }
        if (!any) { prom = b; break; }
      }
      if (prom >= 0) red.push_back(prom); else { int sc = 0; merge(br, bb, sc); lg.clear(); }
    }
    VI pos(n, -1); int m = red.size(); for (int i = 0; i < m; i++) pos[red[i]] = i;
    D.t.assign(m + 1, {}); D.acc.assign(m + 1, 0); D.t[m].fill(m);
    for (int i = 0; i < m; i++) { D.acc[i] = g[red[i]].l > 0; for (int a = 0; a < A; a++) { int y = g[red[i]].t[a]; D.t[i][a] = y < 0 ? m : pos[f(y)]; } }
    return true;
  }
};

// ---- the reader of one trip (as backward.py) ------------------------------------------------------------------------
struct St { int k, p, x; int code() const { return k * 4096 + p * 64 + x; } };
enum { START, RUN, HALF, Z1, Z2, COPY, END };
static void blk(string &o, int x, int &p) {
  if (x == 1) { p += 3; return; }
  size_t s = o.size();
  if (x % 2) o += char(2), o.append((x - 3) / 2, 1); else o.append(x / 2, 1);
  o[s] += p; p = 2;
}
static bool rd(St s, int a, string &o, St &n) {  // a = -1: end of the word; false: halt
  int p = s.p, x = s.x;
  if (s.k == START) { n = {a > 0 ? RUN : END, 0, a > 0 ? a : 0}; return true; }
  if (s.k == COPY) { if (a < 0) n = {END, 0, 0}; else o += char(a), n = s; return true; }
  if (s.k == HALF) { if (a >= 0) { n = {RUN, p, a + 1}; return true; } x = 1; }
  if (s.k == Z2 && a > 0) return false;
  if (a < 0 || s.k == Z2) { blk(o, x + 1, p); o += char(1 + p); n = {a < 0 ? END : COPY, 0, 0}; return true; }
  if (s.k == RUN && a == 0) { n = {Z1, p, x}; return true; }
  if (s.k == Z1) { if (a == 0) { n = {Z2, p, x}; return true; } blk(o, x + 3, p); o += char(a); n = {COPY, 0, 0}; return true; }
  blk(o, x, p);
  if (a == 1) n = {HALF, p, 0}; else o += char(1 + p), o += char(a - 2), n = {COPY, 0, 0};
  return true;
}

static bool next(const string &w, string &r) {
  thread_local Word m; m.set(w[0] - '0', w.substr(1));
  if (!m.trip()) return false;
  r.assign(1, char('0' + m.c)); for (size_t i = 0; i < m.st.size(); i++) r += char('0' + m.get(i));
  return true;
}
static int go(const Dfa &D, int s, const string &o) { for (char ch : o) { if (ch >= A) return -1; s = D.t[s][(int)ch]; } return s; }
static bool accepts(const Dfa &D, const string &w) { int s = 0; for (char ch : w) { if (ch - '0' >= A) return false; s = D.t[s][ch - '0']; } return D.acc[s]; }

// shortest accepted words whose trip halts or leaves the set
static std::vector<string> failures(const Dfa &D, size_t many) {
  int n = D.t.size();
  // shortest continuation from each state to acceptance with a nonzero last entry
  std::vector<string> ext(n); std::vector<char> has(n, 0);
  for (bool ch = true; ch;) { ch = false; for (int i = 0; i < n; i++) if (!has[i]) for (int a = 1; a < A; a++) if (D.acc[D.t[i][a]]) { has[i] = 1; ext[i] = char('0' + a); ch = true; break; }
    if (ch) break; }
  for (bool ch = true; ch;) { ch = false; std::vector<std::pair<int, string>> add;
    for (int i = 0; i < n; i++) if (!has[i]) for (int a = 0; a < A; a++) if (has[D.t[i][a]]) { add.push_back({i, char('0' + a) + ext[D.t[i][a]]}); break; }
    for (auto &x : add) has[x.first] = 1, ext[x.first] = x.second, ch = true; }
  struct Q { St s; int b, own, par; char a; };
  std::vector<Q> q{{{START, 0, 0}, 0, 0, -1, 0}}; std::unordered_set<unsigned long long> seen;
  std::vector<string> res;
  auto word = [&](int i, int a) { string w(1, char('0' + a)); for (; q[i].par >= 0; i = q[i].par) w += q[i].a; std::reverse(w.begin(), w.end()); return w; };
  for (size_t i = 0; i < q.size() && res.size() < 2 * many; i++) {
    for (int a = 0; a < A; a++) {
      Q z = q[i]; int own = D.t[z.own][a];
      if (z.s.k == START && a == 0) continue;
      if (!D.acc[own] && !has[own]) continue;
      string o; St s2; bool ok = rd(z.s, a, o, s2); int b = -1;
      if (ok) { b = go(D, z.b, o); if (s2.p > PMAX) b = -1; }
      if (b < 0) { string w = word(i, a); res.push_back(D.acc[own] && a ? w : w + ext[own]); continue; }
      if (a && D.acc[own]) {
        string e = o; St s3; rd(s2, -1, e, s3);
        while (!e.empty() && e.back() == 0) e.pop_back();
        bool bad;
        if (e.empty()) { string t; bad = !next(word(i, a), t) || !accepts(D, t); }
        else { int c = go(D, z.b, e); bad = c < 0 || !D.acc[c]; }
        if (bad) res.push_back(word(i, a));
      }
      if (!has[own]) continue;
      unsigned long long key = ((unsigned long long)s2.code() << 40) | ((unsigned long long)b << 20) | own;
      if (seen.insert(key).second) q.push_back({s2, b, own, (int)i, char('0' + a)});
    }
  }
  std::stable_sort(res.begin(), res.end(), [](const string &x, const string &y) { return x.size() < y.size(); });
  return res;
}

// ---- one setting ----------------------------------------------------------------------------------------------------
struct Job {
  // the start word and, for the blank-tape run, its first 300 words, then every 60th up to 2,400: all must be in S
  std::vector<string> real() const {
    std::vector<string> r{start}; string x = start, y;
    if (start == "213") for (int t = 1; t <= 2400 && next(x, y); t++) { x = y; if (t <= 300 || t % 60 == 0) r.push_back(x); }
    return r;
  }
  int K, seed, many, chain, shallow; string start = "213", name, line;
  std::set<string> neg; std::map<string, string> imp; Dfa I; long rounds = 0; double secs = 0; std::mutex mu;
  void patterns() {
    std::set<string> G; std::ifstream f("grams.txt"); int k; string w; while (f >> k >> w) if (k == K) G.insert(w);
    std::map<string, int> id; std::vector<string> q{string(K - 1, '^')}; id[q[0]] = 0;
    for (size_t i = 0; i < q.size(); i++) {
      std::array<int, A> r; string p = q[i]; I.acc.push_back(p != "bad" && G.count(p + "$"));
      for (int a = 0; a < A; a++) {
        string y = "bad"; if (p != "bad" && G.count(p + char('0' + a))) y = (p + char('0' + a)).substr(1);
        if (!id.count(y)) { int c = id.size(); id[y] = c; q.push_back(y); }
        r[a] = id[y];
      }
      I.t.push_back(r);
    }
  }
  void learn(const string &w) {
    string t; if (!next(w, t) || !accepts(I, t) || neg.count(t)) { neg.insert(w); return; }
    imp[w] = t;
    std::vector<string> o{w}; string x = t;
    for (int k = 0; k < 60; k++) {
      o.push_back(x); string y;
      if (!next(x, y) || !accepts(I, y)) { for (int i = 0; i < (int)o.size() && i < chain; i++) neg.insert(o[i]); return; }
      x = y;
    }
  }
  Dfa product(const Dfa &D) const {
    std::map<std::pair<int, int>, int> id; std::vector<std::pair<int, int>> q{{0, 0}}; id[q[0]] = 0; Dfa P;
    int bad = -1; for (size_t i = 0; i < I.t.size(); i++) { bool all = !I.acc[i]; for (int a = 0; a < A; a++) all &= I.t[i][a] == (int)i; if (all) bad = i; }
    for (size_t i = 0; i < q.size(); i++) {
      auto p = q[i]; std::array<int, A> r; P.acc.push_back(D.acc[p.first] && I.acc[p.second]);
      for (int a = 0; a < A; a++) {
        std::pair<int, int> y{D.t[p.first][a], I.t[p.second][a]}; if (y.second == bad) y.first = 0;
        if (!id.count(y)) { int c = id.size(); id[y] = c; q.push_back(y); }
        r[a] = id[y];
      }
      P.t.push_back(r);
    }
    return P;
  }
  void seedWords(int L) {
    std::vector<string> cur{""};
    for (int n = 1; n <= L; n++) { std::vector<string> nx; for (auto &w : cur) for (int a = n == 1; a < A; a++) nx.push_back(w + char('0' + a));
      for (auto &w : nx) if (accepts(I, w)) learn(w);
      std::vector<string> keep; for (auto &w : nx) { int s = 0; for (char ch : w) s = I.t[s][ch - '0']; bool dead = !I.acc[s]; if (dead) for (int a = 0; a < A; a++) if (I.t[s][a] != s) dead = false; if (!dead) keep.push_back(w); }
      cur = keep; }
  }
  void save() {
    string p = dir + "/state_" + name + ".txt"; { std::ofstream f(p + ".tmp"); f << rounds << " " << secs << "\n"; for (auto &w : neg) f << "- " << w << "\n"; for (auto &w : imp) f << "> " << w.first << " " << w.second << "\n"; }
    rename((p + ".tmp").c_str(), p.c_str());
  }
  bool load() {
    std::ifstream f(dir + "/state_" + name + ".txt"); if (!f) return false;
    f >> rounds >> secs; string k, w, t; while (f >> k >> w) if (k == "-") neg.insert(w); else f >> t, imp[w] = t;
    return true;
  }
  void run() {
    patterns(); std::vector<string> pos0 = real(); for (auto &w : pos0) if (start == "213" && !accepts(I, w)) { fprintf(stderr, "real word outside the patterns\n"); abort(); }
    if (!load()) seedWords(6);
    double last = now(), t = now(); std::mt19937 rnd(seed + rounds);
    while (!stopAll) {
      Merger m; Dfa D; double a = now(); bool ok = m.run(pos0, neg, imp, shallow, D); if (stopAll) break;
      if (!ok) { std::lock_guard<std::mutex> g(mu); line = name + " CONTRADICTION: the start word is excluded"; std::ofstream(dir + "/contradiction_" + name + ".txt") << rounds << "\n"; return; }
      double b = now(); Dfa P = product(D); auto c = failures(P, many); rounds++;
      if (c.empty()) {
        std::ofstream f(dir + "/found_" + name + ".txt.tmp"); for (size_t i = 0; i < P.t.size(); i++) { f << (int)P.acc[i]; for (int x : P.t[i]) f << " " << x; f << "\n"; } f.close();
        rename((dir + "/found_" + name + ".txt.tmp").c_str(), (dir + "/found_" + name + ".txt").c_str());
        std::lock_guard<std::mutex> g(mu); line = name + " FOUND " + std::to_string(D.t.size()) + " states"; save(); stopAll = true; return;
      }
      for (auto &w : c) { string t; if (!accepts(P, w) || (next(w, t) && accepts(P, t))) { fprintf(stderr, "wrong failure %s\n", w.c_str()); abort(); } }
      size_t sl = c[0].size(), tot = c.size();
      // the shortest half and a random part of the rest
      if (c.size() > (size_t)many) { std::shuffle(c.begin() + many / 2, c.end(), rnd); c.resize(many); }
      for (auto &w : c) learn(w);
      secs += now() - t; t = now();
      char buf[300]; snprintf(buf, 300, "%s round %ld: states %zu, failures %zu%s shortest %zu, neg %zu imp %zu, learn %.1fs check %.1fs, %.0f min", name.c_str(), rounds, D.t.size() - 1, tot, tot >= 2 * (size_t)many ? "+" : "", sl, neg.size(), imp.size(), b - a, now() - b, secs / 60);
      { std::lock_guard<std::mutex> g(mu); line = buf; }
      if (now() - last > 120) save(), last = now();
    }
    save();
  }
};

int main(int ac, char **av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  double limit = atof(av[1]); if (getenv("LR_CKPT")) dir = getenv("LR_CKPT"); T0 = now();
  signal(SIGTERM, [](int) { stopAll = true; });  // longrun ends a chunk this way; the state is saved
  std::vector<Job *> js; std::vector<std::thread> th;
  for (int i = 2; i < ac; i++) { Job *j = new Job; std::istringstream s(av[i]); s >> j->K >> j->seed >> j->many >> j->chain >> j->shallow; string st; if (s >> st) j->start = st; j->name = "K" + std::to_string(j->K) + "s" + std::to_string(j->seed); js.push_back(j); }
  std::atomic<int> live(js.size()); for (Job *j : js) th.emplace_back([j, &live] { j->run(); live--; });
  double lp = 0;
  while (live > 0) {
    std::this_thread::sleep_for(std::chrono::milliseconds(200));
    if (now() - T0 > limit) stopAll = true;
    if (now() - lp > 20) { lp = now(); string all; for (Job *j : js) { std::lock_guard<std::mutex> g(j->mu); printf("%s\n", j->line.c_str()); all += j->line + " | "; } std::ofstream(dir + "/PROGRESS.tmp") << all << "\n"; rename((dir + "/PROGRESS.tmp").c_str(), (dir + "/PROGRESS").c_str()); }
  }
  for (auto &t : th) t.join();
  bool found = false; for (Job *j : js) { printf("%s\n", j->line.c_str()); found |= j->line.find("FOUND") != string::npos; }
  return found ? 0 : 1;
}
