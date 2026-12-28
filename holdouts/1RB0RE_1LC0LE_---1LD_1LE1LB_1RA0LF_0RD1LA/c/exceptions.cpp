// What stands behind a big front number N, and what it costs. State E, left list [1], right list 0 0 0 6 4 5 0 0 N Y.
// The rule: zeros come in pairs, every other number is at least 4. An exception is a run of zeros of another length, or a number 1, 2 or 3.
//   exceptions few SEED SEC NMIN   random Y with 0 to 8 single zeros, N in [NMIN, 2 NMIN)
//   exceptions many SEED SEC NMIN  Y = (0 0 5 0 5)^d 5, d up to N/12
//   exceptions units SEED SEC LEN  Y = u^k, u = LEN pieces out of 0 0 and 4..13, N in [250, 400)
// Each list runs to its next visit (state E, left list [1], right list 0 0 0 6 4 5 ...). Printed: the smallest next front / N, and by how much the
// number of exceptions changed. g++ -O3 -o exceptions exceptions.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> List;  // in Conf the entry nearest the head is the last one

static mt19937_64 rng;
static int below(int n) { return rng() % n; }
static int pop(List &s) {
  if (s.empty()) return 0;
  int a = s.back();
  s.pop_back();
  return a;
}
static void add(List &s, int k) {
  if (s.empty()) s.push_back(k);
  else s.back() += k;
}
static void zeros(List &s, int k) { s.insert(s.end(), k, 0); }

struct Conf {
  char q;
  List l, r;
  bool visit() const {
    size_t m = r.size();
    return q == 'E' && l.size() == 1 && l[0] == 1 && m >= 6 && !r[m - 1] && !r[m - 2] && !r[m - 3] && r[m - 4] == 6 && r[m - 5] == 4 && r[m - 6] == 5;
  }
  bool step() {  // false: the machine halts
    if (q == 'A') {
      int a = pop(r);
      if (a) { add(l, a - 1); l.push_back(1); return true; }
      int b = pop(r);
      add(l, 1);
      if (b) { r.push_back(b - 1); r.push_back(0); q = 'E'; }
      else { add(r, 1); q = 'C'; }
      return true;
    }
    int m = pop(l);
    if (q == 'E') {
      if (m == 0) { add(l, 1); q = 'A'; }
      else if (m == 1) { add(l, 1); add(r, 1); q = 'A'; }
      else if (m == 2) { add(l, 1); zeros(r, 2); }
      else { l.push_back(m - 2); r.push_back(1); q = 'A'; }
      return true;
    }
    switch (m) {
      case 0: return false;
      case 1: add(r, 2); q = 'E'; break;
      case 2: add(r, 3); break;
      case 3: add(l, 2); add(r, 1); zeros(r, 1); q = 'E'; break;
      case 4: add(l, 1); add(r, 2); r.push_back(1); q = 'A'; break;
      case 5: add(l, 1); add(r, 2); zeros(r, 3); q = 'E'; break;
      case 6: add(l, 1); add(r, 1); zeros(r, 5); q = 'E'; break;
      default: l.push_back(m - 6); add(r, 1); r.push_back(4);
    }
    return true;
  }
};

static List repeat(const List &u, int k) {
  List y;
  while (k--) y.insert(y.end(), u.begin(), u.end());
  return y;
}
static List full(int N, const List &y) {
  List p = {0, 0, 0, 6, 4, 5, 0, 0, N};
  p.insert(p.end(), y.begin(), y.end());
  return p;
}
static Conf start(int N, const List &y) {
  List p = full(N, y);
  return {'E', {1}, List(p.rbegin(), p.rend())};
}
// 15 for each word 6 and the first number of at least 26, within 25 entries or behind words only.
static long front(const Conf &c) {
  long words = 0;
  size_t m = c.r.size();
  for (size_t i = 6; i < m && i < 300; i++) {
    int v = c.r[m - 1 - i];
    if (v == 6) words++;
    if (v >= 26) return 15 * words + v;
    if (i > 20 && v != 6) break;
  }
  return 15 * words;
}

static int exceptions(const List &r, size_t skip) {
  List w(r.rbegin() + skip, r.rend());
  while (w.size() && !w.back()) w.pop_back();
  int d = 0;
  for (size_t i = 0; i < w.size();) {
    size_t j = i;
    while (j < w.size() && !w[j]) j++;
    if (j == i) { d += w[i] < 4; i++; }
    else { d += j - i != 2; i = j; }
  }
  return d;
}

static int number() { return below(2) ? 6 : 4 + below(9); }

int main(int c, char **a) {
  string mode = c == 5 ? a[1] : "";
  if (mode != "few" && mode != "many" && mode != "units") { puts("see the first lines of this file"); return 2; }
  rng.seed(atoi(a[2]));
  double sec = atof(a[3]);
  int M = atoi(a[4]);
  long n = 0, halts = 0;
  map<int, pair<double, long>> least;  // exceptions before the visit -> smallest next front / N, lists
  map<int, long> change;
  for (clock_t t0 = clock(); (clock() - t0) / 1e6 < sec; n++) {
    int N = mode == "units" ? 250 + below(150) : M + below(M);
    List y;
    if (mode == "many") {
      y = repeat({0, 0, 5, 0, 5}, below(N / 12 + 1));
      y.push_back(5);
    } else if (mode == "units") {
      List u;
      for (int i = 0; i < M; i++) {
        int t = below(11);
        if (t) u.push_back(3 + t);
        else zeros(u, 2);
      }
      y = repeat(u, max<int>(2, (N / 30 + below(N / 3)) / u.size() * 2));
      if (!y.back()) y.push_back(5);
    } else {
      int single = below(9), len = 6 + below(30);
      for (int i = 0; i < len; i++) {
        if (below(3) == 0 && (y.empty() || y.back())) zeros(y, below(len) < single ? 1 : 2);
        y.push_back(number());
      }
    }
    Conf x = start(N, y);
    int before = exceptions(x.r, 9);
    for (long s = 0; s < 20000000; s++) {
      if (s && x.visit()) {
        auto &z = least[before];
        double q = (double)front(x) / N;
        if (!z.second++ || q < z.first) z.first = q;
        change[exceptions(x.r, 6) - before]++;
        break;
      }
      if (!x.step()) { halts++; break; }
    }
  }
  printf("%ld lists, %ld halts\nexceptions: smallest next front / N (lists)\n", n, halts);
  int k = 0;
  for (auto &z : least) printf("  %d: %.2f (%ld)%s", z.first, z.second.first, z.second.second, ++k % 8 ? "" : "\n");
  printf("\nchange of the number of exceptions:");
  for (auto &z : change) printf(" %d: %ld", z.first, z.second);
  puts("");
}
