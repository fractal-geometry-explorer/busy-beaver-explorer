// How well does a 5 next to the leftmost 3 protect the list of 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA?
//
//   g++ -O2 -std=c++17 -o groups groups.cpp
//   ./groups all 12 3 5             every row of up to 12 h with any distances on the list 3 5 (from the left end): how many
//                                   lists they make, what stands next to the leftmost 3 after many s, and all ends; about 20 s
//   ./groups rows 1 60 12 2 3 80    seed 1, 60 s of computing: random lists of 3 5 and 12 usual blocks, on each a row of 80 h
//                                   with 2 to 3 s after each
// The moves are the general rules of lean/ListRec.lean.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <set>
#include <string>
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
static std::string next(const L &a) {  // what stands next to the leftmost 3
  if (a[0] != 3) return "leftmost block not 3";
  return a.size() < 2 ? "nothing" : a[1] == 3 ? "3 2" : std::to_string(a[1]);
}
static void all(int n, const L &start) {
  std::set<L> cur = {start};
  for (int k = 1; k <= n; k++) {
    std::set<L> now; std::map<std::string, long> end;
    for (const L &b : cur) {
      L a = b;
      try {  // h, then s until the list repeats
        h(a); std::set<L> seen;
        while (seen.insert(a).second) { now.insert(a); s(a); }
        end[next(a)]++;
      } catch (Halt) { end["HALT"]++; } catch (RunsLeft) { end["RUNS LEFT"]++; }
    }
    printf("%d h: %zu lists;", k, now.size());
    for (auto &x : end) printf(" %s: %ld", x.first.c_str(), x.second);
    puts(""); fflush(stdout); cur.swap(now);
  }
}
static void rows(int seed, double sec, int d, int lo, int hi, int n) {
  std::mt19937_64 r(seed); clock_t t0 = clock(); long tries = 0, sent = 0, halts = 0, left = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < sec) {
    L a = {3, 5}; std::vector<int> gaps; tries++;
    for (int i = 0; i < d; i++) { int q = r() % 3; if (q == 2) { a.push_back(3); a.push_back(2); } else a.push_back(5 + q); }
    L a0 = a; const char *e = nullptr;
    try {
      for (int i = 0; i < n; i++) { sent++; gaps.push_back(lo + r() % (hi - lo + 1)); h(a); for (int j = gaps.back(); j > 0; j--) s(a); }
      for (int i = 0; i < 40; i++) s(a);
    } catch (Halt) { halts++; e = "halts"; } catch (RunsLeft) { left++; e = "runs left"; }
    if (e && halts + left < 6) {
      printf("%s: list", e); for (int x : a0) printf(" %d", x);
      printf(", distances"); for (int x : gaps) printf(" %d", x); puts(""); fflush(stdout);
    }
  }
  printf("%ld rows, %ld h: %ld halts, %ld runs to the left\n", tries, sent, halts, left);
}
int main(int c, char **v) {
  if (c > 3 && !strcmp(v[1], "all")) { L a; for (int i = 3; i < c; i++) a.push_back(atoi(v[i])); all(atoi(v[2]), a); }
  else if (c > 7) rows(atoi(v[2]), atof(v[3]), atoi(v[4]), atoi(v[5]), atoi(v[6]), atoi(v[7]));
}
