// cascade MACHINE SIDE J START PERIOD [SHORT] [BAD] [CUT]: 2^J periods of the driven side (SIDE = L or R of the cut in front of cell CUT, 0 = the start cell) at once.
// The other side answers by a word that repeats after PERIOD entries (found in a plain run after START steps; exact when the signal is a
// theorem, lean/Signal.lean of the machine). The tape is a chain of short stretches. For each stretch a table says in which state the part
// behind it returns the head; with it the stretch turns the word of entries into the word for the part behind. Words are trees with shared
// parts, and what a stretch does with a part is remembered. Where a table is wrong the word is halved down to one entry, which is followed
// step by step, and the table is changed; a stretch whose table changes more than BAD times is joined to the next one.
// Proved version (the answer has to depend on the state of entry alone there): tools/lean/TM/Cascade.lean. DUMP=1 prints the cells of the driven side at the end.
// ALTER=n:cells:share:seed runs n changed tapes instead: the last cells of the driven side become random 1s with distances 2 and 3, and 4 or 5
// with probability share; prints how many halt, go on to the end, or need more than 5e6 single steps.
// g++ -O2 -o cascade cascade.cpp && ulimit -s unlimited && ./cascade 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE L 100 1000 2
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
typedef array<int, 6> Table;  // state of return for the state of entry, -1 = not known

int W[6][2], R[6][2], N[6][2];           // write, move (1 = away from the cut), next state (-1 = halt)
int BAD = 2, SHORT = 12;
const long WALK = 200000, BUDGET = 20000;  // steps of one entry in a stretch; new results that one try may work out

struct Halt {};
struct Fail {};
struct Long {};
long walked = 0, walkLimit = LONG_MAX;  // single steps of feed; only the tests with changed tapes limit them

// words of entries: 6 * q + p (below 36) is one entry in state q that has to be answered by p, a larger number is a node, -1 is the empty word
struct Node { int a, b; double lg; };
vector<Node> node;
unordered_map<U, int> nodeOf;
int join(int a, int b) {
  if (a < 0) return b;
  if (b < 0) return a;
  U k = ((U)a << 32) | b;
  auto it = nodeOf.find(k);
  if (it != nodeOf.end()) return it->second;
  double x = node[a].lg, y = node[b].lg, m = max(x, y);
  node.push_back({a, b, m + log2(exp2(x - m) + exp2(y - m))});
  return nodeOf[k] = node.size() - 1;
}

long left_ = 0, results = 0, tries = 0, single = 0, joined = 0;

struct Stretch {
  Table g;            // how the part behind answers
  int changes = 0;    // of g
  string cells;
  vector<string> content;
  unordered_map<string, int> contentId;
  unordered_map<U, pair<int, int>> memo;  // (content, word) -> (content, word for the part behind)
  int id(const string& s) {
    auto it = contentId.find(s);
    if (it != contentId.end()) return it->second;
    content.push_back(s);
    return contentId[s] = content.size() - 1;
  }
  void forget() { content.clear(); contentId.clear(); memo.clear(); }
  pair<int, int> run(int s, int n) {
    U k = ((U)s << 32) | n;
    auto it = memo.find(k);
    if (it != memo.end()) return it->second;
    if (left_-- <= 0) throw Fail();
    pair<int, int> r;
    if (n < 36) {
      string t = content[s];
      int w = t.size(), x = 0, q = n / 6, out = -1;
      for (long i = 0; x >= 0; i++) {
        if (i > WALK) throw Fail();
        if (x == w) { if (g[q] < 0) throw Fail(); out = join(out, 6 * q + g[q]); q = g[q]; x--; continue; }
        int b = t[x] - '0', p = N[q][b];
        if (p < 0) throw Fail();
        t[x] = '0' + W[q][b]; x += R[q][b]; q = p;
      }
      if (q != n % 6) throw Fail();
      r = {id(t), out};
    } else {
      int a = node[n].a, b = node[n].b;
      auto u = run(s, a), v = run(u.first, b);
      r = {v.first, join(u.second, v.second)};
    }
    results++;
    return memo[k] = r;
  }
};

deque<Stretch> S;
double done = 0;
mt19937 rng(1);

// the stretches from i0 on take a whole word, if the tables allow it
bool pass(size_t i0, int n) {
  tries++;
  left_ = BUDGET;
  vector<int> res;
  for (size_t i = i0; n >= 0; i++) {
    if (i == S.size()) return false;
    try {
      auto r = S[i].run(S[i].id(S[i].cells), n);
      res.push_back(r.first);
      n = r.second;
    } catch (Fail&) { return false; }
  }
  for (size_t i = 0; i < res.size(); i++) S[i0 + i].cells = S[i0 + i].content[res[i]];
  return true;
}

// one entry into the stretches from i on, step by step where the tables fail; returns the state in which the head comes out
int feed(size_t i, int q, int guess) {
  if (guess >= 0 && pass(i, 6 * q + guess)) return guess;
  int x = 0;
  while (x >= 0) {
    Stretch& s = S[i];
    if (x == (int)s.cells.size()) {
      if (i + 1 == S.size()) {
        if (x < 2 * SHORT) { s.cells += '0'; continue; }
        Stretch z; z.g.fill(-1); z.cells = "0"; S.push_back(z);
      }
      int p = feed(i + 1, q, S[i].g[q]);
      Stretch &t = S[i], &u = S[i + 1];
      if (t.g[q] != p) {
        if (t.g[q] >= 0) t.changes++;
        t.g[q] = p;
        t.forget();
        if (t.changes > BAD) {
          joined++;
          t.cells += u.cells; t.g = u.g; t.changes = u.changes; t.forget();
          S.erase(S.begin() + i + 1);
        }
      }
      q = p; x--;
      continue;
    }
    int b = s.cells[x] - '0', p = N[q][b];
    if (p < 0) throw Halt();
    if (++walked > walkLimit) throw Long();
    s.cells[x] = '0' + W[q][b]; x += R[q][b]; q = p;
  }
  return q;
}

void report(const char* what, clock_t t0) {
  size_t cells = 0;
  for (auto& s : S) cells += s.cells.size();
  printf("%s: 2^%.2f entries, %zu cells in %zu stretches, %zu nodes, %ld results, %ld tries, %ld single entries, %ld joined, %.1f s\n",
         what, log2(done + 1), cells, S.size(), node.size(), results, tries, single, joined, (clock() - t0) / 1e6);
  fflush(stdout);
}

void exec(int n) {
  if (pass(0, n)) { done += exp2(node[n].lg); return; }
  if (n >= 36) { int b = node[n].b; exec(node[n].a); exec(b); return; }
  single++;
  if (feed(0, n / 6, -1) != n % 6) { puts("the driven side does not answer by its table"); exit(1); }
  done++;
  for (size_t i = 0; i < S.size(); i++) {  // long stretches are cut at a random place
    int w = S[i].cells.size();
    if (w < 3 * SHORT) continue;
    int k = SHORT + rng() % (w - 2 * SHORT + 1);
    Stretch z;
    z.g = S[i].g; z.changes = S[i].changes; z.cells = S[i].cells.substr(k);
    S[i].cells.resize(k); S[i].g.fill(-1); S[i].changes = 0; S[i].forget();
    S.insert(S.begin() + i + 1, z);
  }
}

int main(int c, char** v) {
  if (c < 6) { fputs("usage: cascade MACHINE SIDE J START PERIOD [SHORT] [BAD] [CUT]\n", stderr); return 2; }
  string M = v[1];
  bool lside = v[2][0] == 'L';
  int J = atoi(v[3]), P = atoi(v[5]);
  long start = atof(v[4]);
  if (c > 6) SHORT = atoi(v[6]);
  if (c > 7) BAD = atoi(v[7]);
  int cut = c > 8 ? atoi(v[8]) : 0;
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    string x = M.substr(s * 7 + 3 * b, 3);
    W[s][b] = x[0] == '1'; R[s][b] = (x[1] == 'L') == lside ? 1 : -1; N[s][b] = x[2] == '-' ? -1 : x[2] - 'A';
  }
  for (int i = 0; i < 36; i++) node.push_back({-1, -1, 0});
  clock_t t0 = clock();
  // a plain run up to the first entry after START steps, and the crossings of four periods from there
  const int O = 1 << 20;
  vector<char> t(2 * O);
  vector<int> ev;
  string cells;
  int x = lside ? cut - 1 : -cut, s = 0;  // cells of the driven side are 0, 1, ...
  for (long i = 1; (int)ev.size() < 4 * P; i++) {
    int b = t[x + O], p = N[s][b];
    if (p < 0) { puts("halts in the plain run"); return 0; }
    t[x + O] = W[s][b];
    int d = R[s][b];
    bool in = d > 0 && x == -1, out = d < 0 && x == 0;
    x += d; s = p;
    if (abs(x) >= O) { puts("the plain run leaves its tape"); return 1; }
    if (in && i > start && cells.empty()) {
      for (int k = 0; k < O; k++) cells += '0' + t[O + k];
      while (cells.size() > 1 && cells.back() == '0') cells.pop_back();
    }
    if ((in || out) && cells.size()) ev.push_back(p);
  }
  for (int k = 0; k < 2 * P; k++) if (ev[k] != ev[k + 2 * P]) { puts("the word does not repeat with this period"); return 1; }
  function<int(int, int)> build = [&](int l, int r) { return r - l == 1 ? 6 * ev[2 * l] + ev[2 * l + 1] : join(build(l, (l + r) / 2), build((l + r) / 2, r)); };
  auto begin = [&](const string& tape) {
    S.clear(); node.resize(36); nodeOf.clear(); done = 0; walked = 0;
    Stretch first;
    first.g.fill(-1); first.cells = tape;
    S.push_back(first);
    return build(0, P);
  };
  auto rounds = [&](int n, bool talk) {
    exec(n);
    for (int j = 0; j < J; j++) {
      exec(n);
      n = join(n, n);
      if (talk && j % 20 == 19) report("so far", t0);
    }
  };
  if (const char* a = getenv("ALTER")) {
    int tapes; long len; double share; unsigned seed;
    if (sscanf(a, "%d:%ld:%lf:%u", &tapes, &len, &share, &seed) != 4) { fputs("ALTER=n:cells:share:seed\n", stderr); return 2; }
    mt19937 r(seed);
    uniform_real_distribution<double> u(0, 1);
    int halts = 0, ends = 0, longs = 0;
    walkLimit = 5000000;
    for (int i = 0; i < tapes; i++) {
      string t = cells.substr(0, max(1L, (long)cells.size() - len));
      while (t.size() > 1 && t.back() == '0') t.pop_back();
      while (t.size() < cells.size()) t += string((u(r) < share ? 4 : 2) + r() % 2 - 1, '0') + "1";
      int n = begin(t);
      try { rounds(n, false); ends++; } catch (Halt&) { halts++; } catch (Long&) { longs++; }
    }
    printf("%d halt, %d reach 2^%d rounds, %d need too many single steps\n", halts, ends, J, longs);
    return 0;
  }
  int n = begin(cells);
  try { rounds(n, true); } catch (Halt&) { report("HALT after", t0); return 0; }
  report("no halt", t0);
  if (getenv("DUMP")) { for (auto& z : S) printf("%s", z.cells.c_str()); puts(""); }
}
