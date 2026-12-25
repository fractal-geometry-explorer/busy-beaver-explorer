// 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA: how much of the regular right part can a left part w destroy?
// Start: w, then N copies of 11100, then 110 with C on the last cell. Reports halts and the largest fall of the regular length
// below its start, over V visits to fresh right cells.
//   g++ -O2 -o left_parts left_parts.cpp
//   ./left_parts random LEN N TRIALS V SEED      random w
//   ./left_parts all LEN N V                     every w of LEN cells
//   ./left_parts pump MAXU MAXY                  w = u^m y for all short u, y, with 48 and 96 cells of u
//   ./left_parts climb LEN SECONDS SEED          search for the w of LEN cells with the largest fall (simulated annealing)
//   ./left_parts like LEN ORDER TRIALS SEED      random w with the ORDER-cell statistics of the run's own left part (visit 12,000)
#include <algorithm>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
static const char *TM = "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA";
static char t[1 << 20];
static int W[12], D[12], X[12];

static int fall(const string &w, int copies, int visits, bool &halt) {
  string u = w;
  for (int i = 0; i < copies; i++) u += "11100";
  u += "110";
  const int O = 1 << 19;
  for (size_t z = 0; z < u.size(); z++) t[O + z] = u[z] - '0';
  int p = O + u.size() - 1, s = 2, lo = O, hi = p, start = copies * 5 + 3, least = start;
  halt = false;
  for (int n = 0; n < visits;) {
    int k = 2 * s + t[p];
    if (X[k] < 0) { halt = true; break; }
    t[p] = W[k]; p += D[k]; s = X[k];
    lo = min(lo, p);
    if (p <= hi) continue;
    hi = p; n++;
    int j = hi - 3;
    while (j - 5 >= lo - 9 && t[j] == t[j - 5]) j--;
    least = min(least, hi - j);
  }
  fill(t + lo - 2, t + hi + 3, 0);
  return start - least;
}

static void climb(int len, double seconds, int seed) {
  mt19937 rng(seed);
  string best;
  int top = -1;
  bool h;
  auto now = [] { return double(clock()) / CLOCKS_PER_SEC; };
  double begin = now(), piece = seconds / 6;
  for (int round = 0; round < 6; round++) {
    string w, u;
    for (int i = 1 + rng() % 12; i > 0; i--) u += char('0' + (rng() & 1));
    while ((int)w.size() < len) w += round % 2 ? u : string(1, char('0' + (rng() & 1)));
    w.resize(len);
    int f = fall(w, len / 2 + 30, 3 * len, h);
    for (double done; (done = (now() - begin) / piece - round) < 1;) {
      string x = w;
      int a = rng() % len, b = rng() % len, l = 1 + rng() % min(len / 2, 20), q = 1 + rng() % 8;
      switch (rng() % 4) {
        case 0: x[a] ^= 1; break;                                              // flip a cell
        case 1: for (int i = 0; i < l && a + i < len; i++) x[a + i] = w[(b + i) % len]; break;  // copy a piece
        case 2: for (int i = max(a, q); i < min(len, a + l); i++) x[i] = x[i - q]; break;       // make a piece periodic
        default: x.erase(a, 1); x.insert(x.begin() + b, char('0' + (rng() & 1)));               // shift a piece
      }
      int g = fall(x, len / 2 + 30, 3 * len, h);
      if (h) printf("HALT %s\n", x.c_str());
      if (g >= f || exp((g - f) / (1.5 * (1 - done) + 0.05)) > rng() / 4294967296.0) w = x, f = g;
      if (f > top) top = f, best = w;
    }
  }
  printf("%d cells: largest fall found %d, %s\n", len, top, best.c_str());
}

static string run_left(int visits) {
  static vector<char> u(3000000);
  int p = 1500000, hi = p, lo = p, s = 0;
  while (visits) {
    int k = 2 * s + u[p];
    u[p] = W[k]; p += D[k]; s = X[k];
    lo = min(lo, p);
    if (p > hi) hi = p, visits--;
  }
  int j = hi - 3;
  while (u[j] == u[j - 5]) j--;
  string w;
  for (int i = lo; i <= j; i++) w += char('0' + u[i]);
  return w;
}

static string bits(int m, int l) {
  string s;
  while (l--) s += char('0' + (m >> l & 1));
  return s;
}

int main(int argc, char **argv) {
  for (int k = 0; k < 12; k++) {
    const char *q = TM + (k / 2) * 7 + (k % 2) * 3;
    X[k] = *q == '-' ? -1 : q[2] - 'A';
    W[k] = q[0] - '0';
    D[k] = q[1] == 'R' ? 1 : -1;
  }
  string mode = argv[1];
  auto arg = [&](int i) { return atoi(argv[i]); };
  bool h;
  if (mode == "pump") {
    vector<pair<pair<int, int>, string>> out;
    for (int lu = 1; lu <= arg(2); lu++) for (int u = 0; u < 1 << lu; u++)
      for (int ly = 0; ly <= arg(3); ly++) for (int y = 0; y < 1 << ly; y++) {
        int f[2];
        for (int i = 0; i < 2; i++) {
          string w;
          for (int m = 0; m < (48 << i) / lu; m++) w += bits(u, lu);
          f[i] = fall(w + bits(y, ly), 80 << i, 90 << i, h);
          if (h) printf("HALT ");
        }
        out.push_back({{f[1], f[0]}, "(" + bits(u, lu) + ")^m " + bits(y, ly)});
      }
    sort(out.rbegin(), out.rend());
    printf("%zu words; largest falls with 96 and 48 cells:\n", out.size());
    for (size_t i = 0; i < out.size() && i < 10; i++)
      printf("%4d %4d  %s\n", out[i].first.first, out[i].first.second, out[i].second.c_str());
    return 0;
  }
  if (mode == "climb") {
    climb(arg(2), atof(argv[3]), arg(4));
    return 0;
  }
  if (mode == "like") {
    int len = arg(2), order = arg(3), trials = arg(4), mask = (1 << order) - 1;
    string left = run_left(12000);
    vector<int> seen(2 << order);  // seen[order cells, next cell]
    for (size_t i = order; i < left.size(); i++) seen[stoi(left.substr(i - order, order + 1), nullptr, 2)]++;
    mt19937 rng(arg(5));
    map<int, int> hist;
    for (int i = 0; i < trials; i++) {
      string w = left.substr(rng() % (left.size() - order - 1), order);
      int st = stoi(w, nullptr, 2);
      while ((int)w.size() < len) {
        unsigned zero = seen[2 * st], one = seen[2 * st + 1];
        int b = zero + one ? rng() % (zero + one) >= zero : rng() & 1;
        w += char('0' + b);
        st = (2 * st + b) & mask;
      }
      hist[fall(w, 140, 400, h)]++;
      if (h) printf("HALT %s\n", w.c_str());
    }
    printf("run's left part: %zu cells; %d samples of %d cells; fall: how often at least that\n", left.size(), trials, len);
    int rest = trials;
    for (auto &x : hist) printf("%d: %.6f\n", x.first, double(rest) / trials), rest -= x.second;
    return 0;
  }
  int len = arg(2), copies = arg(3), halts = 0;
  long trials = mode == "all" ? 1L << len : arg(4);
  int visits = mode == "all" ? arg(4) : arg(5);
  mt19937 rng(mode == "all" ? 0 : arg(6));
  map<int, int> hist;
  for (long i = 0; i < trials; i++) {
    string w = mode == "all" ? bits(i, len) : "";
    while ((int)w.size() < len) w += char('0' + (rng() & 1));
    int f = fall(w, copies, visits, h);
    halts += h;
    hist[f]++;
  }
  printf("%ld left parts of %d cells, %d copies: %d halt; largest fall %d\n", trials, len, copies, halts, hist.rbegin()->first);
}
