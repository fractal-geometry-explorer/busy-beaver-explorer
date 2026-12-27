// Lists that halt although a big number N stands in front: state E, left list [1], right list 0 0 0 6 4 5 0 0 N Y.
//   bigfront_halts check                    five halting lists, by the fourteen rules and cell by cell
//   bigfront_halts search SEED SEC NMIN NMAX   N in [NMIN, NMAX), Y = (6 5 1)^k or (8 0 4)^k and up to 11 random entries
//   bigfront_halts units SEED N              Y = u^k for all u of 1 to 3 entries 0..10 and of 4 entries in {0,4,5,6,8,10,15}
//   bigfront_halts written SEED SEC NMIN NMAX  Y = rows of the short pieces that the machine writes itself
//   bigfront_halts blank RULES               the run from blank tape: entries and repeats at the visits
// A visit: state E, left list [1], the right list starts with 0 0 0 6 4 5. Runs stop 400,000 rules after the first visit.
// g++ -O3 -o bigfront_halts bigfront_halts.cpp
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
static string text(const List &u) {
  string s;
  for (int x : u) s += (s.empty() ? "" : " ") + to_string(x);
  return s;
}

// What stands in front at a visit: 15 for each word 6, and the first number of at least 26, within 25 entries or behind words only.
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

struct Result { bool halt, seen; long rules, front; Conf at; };
static Result run(Conf c, long after, long limit = 200000000) {
  Result x = {false, false, 0, 0, {}};
  for (long s = 0; s < limit; s++) {
    if (s && !x.seen && c.visit()) {
      x.seen = true;
      x.front = front(c);
      x.at = c;
      limit = min(limit, s + after);
      if (!after) break;
    }
    if (!c.step()) { x.halt = true; x.rules = s; break; }
  }
  return x;
}

// The machine itself on the same tape; the steps until it halts, or -1.
static long cells(const List &right, long limit) {
  const char *T = "1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA";
  const long size = 1 << 22;
  vector<char> t(size, 0);
  long p = size / 2, x = p + 1;
  t[p] = 1;
  for (int v : right) { while (v--) t[x++] = 1; x++; }
  char q = 'E';
  for (long s = 0; s < limit && p > 1 && p < size - 2; s++) {
    const char *e = T + (q - 'A') * 7 + 3 * t[p];
    if (e[0] == '-') return s;
    t[p] = e[0] - '0';
    p += e[1] == 'R' ? 1 : -1;
    q = e[2];
  }
  return -1;
}

static void check() {
  struct { int N; List u; int k; List tail; } T[] = {
      {201, {8, 0, 4}, 28, {5, 7, 2, 5, 6, 1}}, {401, {6, 5, 1}, 39, {}}, {559, {6, 5, 1}, 58, {0, 0, 0, 8, 4, 6}},
      {1281, {8, 0, 4}, 118, {13}},             {2373, {8, 0, 4}, 209, {0, 4, 0, 5}}};
  for (auto &t : T) {
    List y = repeat(t.u, t.k);
    y.insert(y.end(), t.tail.begin(), t.tail.end());
    Result x = run(start(t.N, y), 400000);
    printf("N = %d, Y = (%s)^%d %s: rules %s after %ld, cells halt after %ld steps\n", t.N, text(t.u).c_str(), t.k, text(t.tail).c_str(),
           x.halt ? "halt" : "DO NOT HALT", x.rules, cells(full(t.N, y), 200000000));
  }
}

static void find_halts(double sec, int A, int B) {
  long n = 0, h = 0;
  for (clock_t t0 = clock(); (clock() - t0) / 1e6 < sec; n++) {
    int N = A + below(B - A), k = N / 12 + below(N / 18);
    List u = below(2) ? List{6, 5, 1} : List{8, 0, 4}, y = repeat(u, k), z;
    for (int m = below(12); m--;) z.push_back(below(3) ? below(14) : 0);
    y.insert(y.end(), z.begin(), z.end());
    Result x = run(start(N, y), 400000);
    if (x.halt) { h++; printf("halt: N = %d after %ld rules, Y = (%s)^%d %s\n", N, x.rules, text(u).c_str(), k, text(z).c_str()); }
  }
  printf("%ld lists, %ld halts\n", n, h);
}

static void units(int N) {
  vector<List> U;
  for (int a = 0; a <= 10; a++) {
    U.push_back({a});
    for (int b = 0; b <= 10; b++) {
      U.push_back({a, b});
      for (int c = 0; c <= 10; c++) U.push_back({a, b, c});
    }
  }
  const List w = {0, 4, 5, 6, 8, 10, 15};
  for (int a : w) for (int b : w) for (int c : w) for (int d : w) U.push_back({a, b, c, d});
  long bad = 0, n = 0;
  for (auto &u : U) {
    int small = 0, tries = 40;
    for (int i = 0; i < tries; i++, n++) {
      int M = N + below(N / 2);
      Result x = run(start(M, repeat(u, M / 30 + below(M / 4))), 0);
      small += x.seen && 2 * x.front < M;
    }
    if (small) { bad++; printf("(%s): next front below N/2 in %d of %d lists\n", text(u).c_str(), small, tries); }
  }
  printf("%ld of %zu patterns, %ld lists\n", bad, U.size(), n);
}

static void written(double sec, int A, int B) {
  const vector<List> U = {{6, 0, 0, 5}, {0, 0, 5}, {0, 0, 10}, {6, 0, 0, 10}, {6, 6, 0, 0, 5}, {6, 4}, {4, 5, 5}, {6, 10}, {6, 5, 5, 0, 0, 5}, {6, 4, 0, 0, 5},
                          {0, 0, 15}, {6, 6, 0, 0, 10}, {5}, {6}, {4}, {0, 0, 5, 5}};
  long n = 0, h = 0, small = 0;
  map<int, long> odd;
  for (clock_t t0 = clock(); (clock() - t0) / 1e6 < sec; n++) {
    int N = A + below(B - A);
    List y = repeat(U[below(U.size())], N / 40 + below(N / 4));
    for (int m = below(7); m--;) { List z = repeat(U[below(U.size())], 1 + below(3)); y.insert(y.end(), z.begin(), z.end()); }
    Result x = run(start(N, y), 400000);
    h += x.halt;
    small += x.seen && 2 * x.front < N;
    for (int v : x.at.r) if (v == 1 || v == 2 || v == 3 || v == 7) odd[v]++;
  }
  printf("%ld lists, %ld next fronts below N/2, %ld halts; entries 1, 2, 3, 7 at the first visit:", n, small, h);
  for (auto &x : odd) printf(" %d: %ld", x.first, x.second);
  puts(odd.empty() ? " none" : "");
}

static void blank(long rules) {
  Conf c = {'A', {}, {}};
  const List P[2] = {{1, 5, 6}, {4, 0, 8}};
  long visits = 0, reps[2] = {0, 0};
  map<int, long> seen;
  for (long s = 0; s < rules; s++) {
    if (c.visit()) {
      visits++;
      for (int v : c.r) seen[min(v, 30)]++;
      for (int t = 0; t < 2; t++)
        for (auto i = c.r.begin(); (i = std::search(i, c.r.end(), P[t].begin(), P[t].end())) != c.r.end(); ++i) reps[t]++;
    }
    if (!c.step()) { puts("halt"); return; }
  }
  printf("%ld visits; 6 5 1 occurs %ld times, 8 0 4 %ld times\nentries (30 = 30 or more):", visits, reps[0], reps[1]);
  for (auto &x : seen) printf(" %d: %ld", x.first, x.second);
  puts("");
}

int main(int c, char **a) {
  string m = c > 1 ? a[1] : "";
  if (m == "check") check();
  else if (m == "blank" && c == 3) blank(atol(a[2]));
  else if (m == "units" && c == 4) { rng.seed(atoi(a[2])); units(atoi(a[3])); }
  else if ((m == "search" || m == "written") && c == 6) {
    rng.seed(atoi(a[2]));
    (m == "search" ? find_halts : written)(atof(a[3]), atoi(a[4]), atoi(a[5]));
  } else { puts("see the first lines of this file"); return 2; }
}
