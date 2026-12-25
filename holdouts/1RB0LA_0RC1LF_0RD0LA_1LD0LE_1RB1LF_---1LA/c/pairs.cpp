// Can two h moves that arrive close together end the run of 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA?  Random lists
// 3 b1 ... bm with every bi a 5, a 6 or a pair 3 2 (read from the left end), m = 1 to 60, then h, 0 to 3 times s, h and
// 150 times s, by the general rules of lean/ListRec.lean.  Counts halts and runs to the left for ever.
//
//   g++ -O2 -std=c++17 -o pairs pairs.cpp && ./pairs 1 900000        seed, number of trials; about 60 s
//   ./pairs 1 900000 5 3     b1 is always a 5 (as in the real run), and groups of 3 h instead of 2
//   ./pairs 1 250000 grown 3   lists built like the left end of the run: from the single block 3 by 4 to 29 lone h, each
//                              followed by 30 or 31 s; also counts the patterns of the first blocks
// `lost`: the run goes on, but the settled list no longer has a 5 next to the leftmost 3.
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <vector>
typedef std::vector<int> L;  // left to right, the nearest block last
struct Halt {};
struct RunsLeft {};
static void s(L &), h(L &);
static void walk(L &a, int r, int z) {
  for (; z >= 2; z -= 2) h(a);
  if (z == 0) a.push_back(3 + r); else { a.push_back(3); a.push_back(r); }
}
static void erase(L &a, int r, int b) {
  if (a.empty()) {
    if (b == 1) a = {1 + r}; else if (b == 2) a = {1, r}; else if (b == 3) a = {4 + r}; else if (b == 4) a = {4, r};
    else { a = {3}; s(a); walk(a, r, b - 5); }
  } else if (b == 1) a.back() += 1 + r;
  else if (b == 2) { a.back()++; a.push_back(r); }
  else { s(a); walk(a, r, b - 3); }
}
static void s(L &a) {
  int b = a.back(); a.pop_back();
  if (b == 1) throw Halt();
  if (b == 2) h(a); else erase(a, 2, b - 2);
}
static void h(L &a) {
  if (a.empty()) throw RunsLeft();
  int b = a.back(); a.pop_back(); erase(a, 3, b);
}
int main(int c, char **v) {
  std::mt19937_64 r(c > 1 ? atoi(v[1]) : 1); long N = c > 2 ? atol(v[2]) : 100000, tot[7] = {}, ha[7] = {}, ru[7] = {}, lost[7] = {};
  bool grown = c > 3 && v[3][0] == 'g'; std::set<std::vector<int>> pat[9];
  int first = c > 3 ? atoi(v[3]) : 0, size = c > 4 ? atoi(v[4]) : 2;
  for (long t = 0; t < N; t++) {
    int m = 1 + r() % 60, g = r() % 4; L a = {3}; a.reserve(300);
    for (int i = 0; i < m; i++) { int q = r() % 3; if (first && !i) q = first - 5; if (q == 2) { a.push_back(3); a.push_back(2); } else a.push_back(5 + q); }
    if (grown) {
      m = 0; a = {3}; for (int i = 4 + r() % 26; i > 0; i--) { h(a); for (int j = 30 + r() % 2; j > 0; j--) s(a); }
      std::vector<int> q; for (size_t i = 1; i < a.size() && q.size() < 8;) { q.push_back(a[i]); i += a[i] == 3 ? 2 : 1; pat[q.size()].insert(q); }
    }
    L a0 = a; tot[m / 10]++; const char *e = nullptr;
    try {
      h(a); for (int k = 1; k < size; k++) { if (k > 1) g = r() % 4; for (int i = 0; i < g; i++) s(a); h(a); }
      for (int i = 0; i < 150; i++) s(a);
      if (a.size() > 1 && a[1] != 5) lost[m / 10]++;
    }
    catch (Halt) { ha[m / 10]++; e = "halts"; } catch (RunsLeft) { ru[m / 10]++; e = "runs left"; }
    if (e && ha[0] + ha[1] + ha[2] + ha[3] + ha[4] + ha[5] + ha[6] < 2) { printf("%s, %d s between:", e, g); for (int x : a0) printf(" %d", x); puts(""); }
  }
  for (int i = 0; i < 7; i++) if (tot[i]) printf("m from %d: %ld trials, %ld halt, %ld run left for ever, %ld lost\n", 10 * i, tot[i], ha[i], ru[i], lost[i]);
  if (grown) { printf("patterns of the first 1 to 8 blocks:"); for (int k = 1; k < 9; k++) printf(" %zu", pat[k].size()); puts(""); }
}
