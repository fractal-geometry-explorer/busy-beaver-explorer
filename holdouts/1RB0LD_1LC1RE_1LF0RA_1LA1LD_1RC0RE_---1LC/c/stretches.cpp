/* Right sides of 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC cut into stretches at every 00.  (README, "Stretches")
 *   g++ -O2 -std=c++17 -o stretches stretches.cpp
 *   stretches list 24 17        which stretches are safe, and are right sides made of safe stretches safe?  box 24, right sides up to 17 cells; 1 s
 *   stretches walk 60 60 1      random runs: 60 free cells each, 60 s, seed 1; which kinds of stretches occur
 * The head is on a cell of the left side that was never read, in state A or D (no other state gets there); its value is free.  A right side is written outward from the head.
 * Unsafe: some values of the free cells lead to a halt while the right side has at most BOX cells and nothing beyond its known cells is read.  Safe: not unsafe (so it is relative to the box). */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u;
typedef string S;
static const char *M = "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC";
static int nx[6][2], wr[6][2], mv[6][2];
enum { BACK, HALT, BEYOND, LONG };

/* cell c, then the cells of w; blank: cells beyond w are 0, otherwise reading them ends the trip */
static int trip(int &q, S &w, int c, bool blank) {
  static vector<char> t;
  t.assign(1, c);
  for (char x : w) t.push_back(x - '0');
  for (long p = 0, k = 0; k < 2000000; k++) {
    if (p == (long)t.size()) { if (!blank) return BEYOND; t.push_back(0); }
    int b = t[p];
    if (nx[q][b] < 0) return HALT;
    t[p] = wr[q][b]; p += mv[q][b]; q = nx[q][b];
    if (p < 0) {
      w.clear();
      for (char x : t) w += char('0' + x);
      if (blank) while (!w.empty() && w.back() == '0') w.pop_back();
      return BACK;
    }
  }
  return LONG;
}
static vector<S> cut(const S &w) { /* stretches; w starts and ends with 1 */
  vector<S> p;
  size_t a = 0, k;
  while ((k = w.find("00", a)) != S::npos) { p.push_back(w.substr(a, k - a)); a = w.find('1', k); }
  p.push_back(w.substr(a));
  return p;
}
static S word(u z, int n) { S w; for (int i = 0; i < n; i++) w += char('0' + (z >> i & 1)); return w; }
static u number(const S &w) { u z = 0; for (size_t i = 0; i < w.size(); i++) z |= (u)(w[i] - '0') << i; return z; }

static void list(int box, int top) {
  vector<vector<char>> bad[2]; /* A, D */
  for (auto &b : bad) b.resize(box + 2);
  for (int n = box; n >= 0; n--) for (int d = 0; d < 2; d++) {
    bad[d][n].assign(1ull << n, 0);
    for (u z = 0; z < 1ull << n; z++) for (int c = 0; c < 2; c++) {
      int q = d ? 3 : 0;
      S w = word(z, n);
      int r = trip(q, w, c, false);
      if (r == HALT || (r == BACK && n < box && bad[q == 3][n + 1][number(w)])) { bad[d][n][z] = 1; break; }
    }
  }
  auto safe = [&](const S &x) { u z = number(x); return !bad[0][x.size() + 2][z] && !bad[1][x.size() + 2][z]; };
  long other = 0;
  for (int d = 0; d < 2; d++) for (int n = 3; n <= 16; n++) for (u z = 0; z < 1ull << n; z++)
    if (bad[d][n][z] && !bad[d][n - 1][z & ((1ull << (n - 1)) - 1)] && z >> (n - 3) != 1) other++;
  printf("shortest unsafe beginnings of 3 to 16 cells that do not end in 100: %ld\n", other);
  long n01 = 0, s01 = 0, n11 = 0, s11 = 0, all = 0, wrong = 0, one = 0, oneunsafe = 0;
  for (int n = 3; n <= top; n++) for (u z = 0; z < 1ull << n; z++) {
    if (!(z & 1) || !(z >> (n - 1) & 1)) continue;
    S w = word(z, n);
    if (w.find("000") != S::npos) continue;
    vector<S> p = cut(w);
    bool s = safe(w);
    if (p.size() == 1) { if (n > 15) continue; if (w[n - 2] == '0') n01++, s01 += s; else n11++, s11 += s; continue; }
    bool good = p[0] != "1", lone = false;
    for (auto &x : p) if (x == "1") lone = true; else if (!safe(x)) good = false;
    if (good) { all++; wrong += !s; if (lone) one++, oneunsafe += !s; }
  }
  printf("stretches of 3 to 15 cells ending in 01: %ld, safe %ld; ending in 11: %ld, safe %ld\n", n01, s01, n11, s11);
  printf("right sides of 2 or more stretches, each safe or (not the first) a single 1: %ld, unsafe %ld; with a single 1: %ld, unsafe %ld\n", all, wrong, one, oneunsafe);
}
static void walk(int cells, double seconds, int seed) {
  mt19937_64 R(seed);
  map<S, pair<long, S>> kinds;
  long n = 0, halts = 0;
  for (clock_t t0 = clock(); double(clock() - t0) / CLOCKS_PER_SEC < seconds;) {
    int q = 0, bias = 1 + R() % 7;
    S w;
    trip(q, w, 0, true);
    for (int i = 0; i < cells; i++) {
      int r = trip(q, w, (int)(R() % 8) < bias, true);
      if (r == HALT) halts++;
      if (r != BACK) break;
      n++;
      S key, x = w.substr(w.find('1'));
      vector<S> p = cut(x);
      for (size_t j = 0; j < p.size(); j++) if (p[j].size() > 1 && p[j][p[j].size() - 2] == '1') key += j + 1 == p.size() ? " last-ends-11" : " inner-ends-11";
      if (x.find("000") != S::npos) key += " 000";
      auto &k = kinds[key];
      if (!k.first++ || w.size() < k.second.size()) k.second = S(1, char('A' + q)) + w;
    }
  }
  printf("%ld right sides, %ld halts\n", n, halts);
  for (auto &k : kinds) printf("%12ld %s   %s\n", k.second.first, k.first.empty() ? " all stretches end in 01 (or are a single 1), gaps 00" : k.first.c_str(), k.second.second.c_str());
}
int main(int c, char **v) {
  for (int q = 0; q < 6; q++) for (int b = 0; b < 2; b++) {
    const char *a = M + 7 * q + 3 * b;
    nx[q][b] = a[0] == '-' ? -1 : a[2] - 'A'; wr[q][b] = a[0] == '1'; mv[q][b] = a[1] == 'R' ? 1 : -1;
  }
  if (c == 4 && !strcmp(v[1], "list")) list(atoi(v[2]), atoi(v[3]));
  else if (c == 5 && !strcmp(v[1], "walk")) walk(atoi(v[2]), atof(v[3]), atoi(v[4]));
  else return 2;
}
