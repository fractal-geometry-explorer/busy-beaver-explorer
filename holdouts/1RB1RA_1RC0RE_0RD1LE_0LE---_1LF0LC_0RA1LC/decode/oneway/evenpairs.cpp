// Pairs of neighbouring even entries, the first thing a halt needs (../STACK.md, "Even pairs").
//
//   g++ -O2 -std=c++17 -o evenpairs evenpairs.cpp
//   ./evenpairs words L                      all words of L entries 0..6 without such a pair: how can a trip make one?
//   ./evenpairs clusters SEED N F K G W T    N random clusters between long runs: up to F fronts, up to W walls at least K copies
//                                            apart, gaps up to G, T trips; how many ever make a pair?
//   ./evenpairs left SEED N F K G W T        the same at the left end of the word
//   ./evenpairs right SEED N FMIN FMAX G ODD T  fronts and walls next to 40 untouched walls (ODD percent odd runs): which stage is reached?
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
typedef std::vector<int> V;
static bool halted;
static int stage;                       // 0 no even pair, 1 some pair, 2: 6 2, 3: 4 2, 4: 2 2
static V o;
static const char *P[] = {"3", "1", "31", "11"};
static void lit(int v) { o.push_back(v); }
static void block(int x, int &p) {
  if (x == 1) { p += 3; return; }
  if (x % 2 == 0) { lit(1 + p); for (int i = 1; i < x / 2; i++) lit(1); }
  else { lit(2 + p); for (int i = 0; i < (x - 3) / 2; i++) lit(1); }
  p = 2;
}
// one trip; st.back() is the leftmost entry. inside: the trip arrives after a 1 (state W, p = 2) and may leave on the right
static void trip(V &st, bool inside) {
  o.clear(); int p = inside ? 2 : 0, x = 0; char k = inside ? 'W' : 'I';
  while (true) {
    if (inside && st.empty()) break;
    int a = 0; if (!st.empty()) { a = st.back(); st.pop_back(); }
    if (k == 'I') { x = a; k = 'S'; continue; }
    if (k == 'W') { x = a + 1; k = 'S'; continue; }
    if (k == 'S') {
      if (a == 1) { block(x, p); k = 'W'; continue; }
      if (a >= 2) { block(x, p); lit(1 + p); lit(a - 2); break; }
      k = 'Z'; continue;
    }
    if (k == 'Z') { if (a >= 1) { block(x + 3, p); lit(a); break; } k = 'z'; continue; }
    if (a >= 1) { halted = true; return; }
    block(x + 1, p); lit(1 + p); break;
  }
  size_t n = o.size(); if (!st.empty()) o.push_back(st.back());
  for (size_t i = 0; i + 1 < o.size(); i++) {
    int a = o[i], b = o[i + 1]; if (a % 2 || b % 2) continue;
    if (!inside && st.empty() && i + 2 == o.size() && b == 0) continue;   // a zero before the blank end is no entry
    int q = b != 2 ? 1 : a == 6 ? 2 : a == 4 ? 3 : a == 2 ? 4 : 1; if (q > stage) stage = q;
  }
  while (n-- > 0) st.push_back(o[n]);
  if (!inside) while (!st.empty() && st[0] == 0) st.erase(st.begin());
}
static V stack(const std::string &w, size_t skip) { V st; for (size_t i = w.size(); i-- > skip;) st.push_back(w[i] - '0'); return st; }
static bool pair(const std::string &w) { for (size_t i = 0; i + 1 < w.size(); i++) if (w[i] % 2 == 0 && w[i + 1] % 2 == 0) return true; return false; }

static void words(int L) {
  long tot = 0, made = 0, k[5] = {0}, h = 0; std::string d(L, '0');
  while (true) {
    if (d[0] != '0' && d[L - 1] != '0' && !pair(d)) {
      tot++; V st = stack(d, 0); halted = false; stage = 0; trip(st, false); if (halted) h++;
      if (stage) {
        made++; int s = 4;
        if (d[0] == '1') s = 0; else if (d[0] == '3') s = 1;
        else for (int i = 1; i + 1 < L && d[i] == '1' && s == 4; i += 2) { if (d[i + 1] == '0') s = 2; else if (d[i + 1] == '2') s = 3; }
        k[s]++;
      }
    }
    int i = L - 1; while (i >= 0 && d[i] == '6') d[i--] = '0';
    if (i < 0) break;
    d[i]++;
  }
  printf("length %d: %ld words; %ld make a pair: start 1 %ld, start 3 %ld, crosses 1 0 %ld, crosses 1 2 %ld, other %ld; halts %ld\n", L, tot, made, k[0], k[1], k[2], k[3], k[4], h);
}
static std::string run(int g) { std::string s; while (g-- > 0) s += "13"; return s; }
static std::string show(int g) { return g ? "[" + std::to_string(g) + "]" : ""; }

static void clusters(bool inside, char **a) {
  std::mt19937 r(atoi(a[0])); int N = atoi(a[1]), F = atoi(a[2]), K = atoi(a[3]), G = atoi(a[4]), Wm = atoi(a[5]), T = atoi(a[6]); long bad = 0, halt = 0, n = 0; std::string ex;
  for (int t = 0; t < N; t++) {
    int w = r() % (Wm + 1), f = r() % (F + 1); V q(w, 1); for (int i = 0; i < f; i++) q.insert(q.begin() + r() % (q.size() + 1), 0);
    int since = inside ? 100 : 0, lead = r() % 3 + 4, last = 40 + r() % 4;
    std::string word = inside ? run(lead) : std::string(1, "12455"[r() % 5]), s = inside ? show(lead) : word;
    for (int z : q) {
      int g = r() % (G + 1); if (z && since + g < K) g = K - since;
      std::string x = z ? "14" : P[r() % 4]; since = z ? 0 : since + g; word += run(g) + x; s += show(g) + x;
    }
    word += run(last) + (inside ? "" : "14"); s += show(last); if (pair(word)) continue;
    n++; V st = stack(word, inside); halted = false; stage = 0;
    for (int i = 0; i < T && !stage && !halted; i++) trip(st, inside);
    halt += halted; if (stage) { if (!bad++ || s.size() < ex.size()) ex = s; }
  }
  printf("%ld clusters: %ld make a pair, %ld halt %s\n", n, bad, halt, ex.c_str());
}
static void right(char **a) {
  std::mt19937 r(atoi(a[0])); int N = atoi(a[1]), f0 = atoi(a[2]), f1 = atoi(a[3]), G = atoi(a[4]), odd = atoi(a[5]), T = atoi(a[6]); long c[5] = {0}, halt = 0; std::string ex[5];
  for (int t = 0; t < N; t++) {
    int f = f0 + r() % (f1 - f0 + 1); V q(r() % 6, 1); for (int i = 0; i < f; i++) q.insert(q.begin() + r() % (q.size() + 1), 0);
    std::string word = run(4) + "14", s = show(4) + "14"; bool wall = true;
    for (int z : q) {
      int g = r() % (G + 1); if (z) { g = 2 * (r() % (G / 2 + 1)); if ((int)(r() % 100) < odd) g++; if (wall && !g) g = 2; }
      std::string x = z ? "14" : P[r() % 4]; wall = z; word += run(g) + x; s += show(g) + x;
    }
    if (q.empty() || !q.back()) { int g = r() % (G + 1); word += run(g); s += show(g); }
    for (int i = 0; i < 40; i++) word += "14";
    if (pair(word)) continue;
    V st = stack(word, 1); halted = false; stage = 0;
    for (int i = 0; i < T && !halted; i++) trip(st, true);
    c[stage]++; halt += halted; if (ex[stage].empty() || s.size() < ex[stage].size()) ex[stage] = s;
  }
  printf("no pair %ld, a pair but no 6 2 %ld, 6 2 %ld, 4 2 %ld, 2 2 %ld, halted %ld\n", c[0], c[1], c[2], c[3], c[4], halt);
  for (int i = 2; i < 5; i++) if (c[i]) printf("  stage %d, for example %s then untouched walls\n", i, ex[i].c_str());
}
int main(int ac, char **av) {
  std::string m = ac > 1 ? av[1] : "";
  if (m == "words" && ac == 3) words(atoi(av[2]));
  else if ((m == "clusters" || m == "left") && ac == 9) clusters(m == "clusters", av + 2);
  else if (m == "right" && ac == 9) right(av + 2);
  else { puts("see the top of evenpairs.cpp"); return 1; }
}
