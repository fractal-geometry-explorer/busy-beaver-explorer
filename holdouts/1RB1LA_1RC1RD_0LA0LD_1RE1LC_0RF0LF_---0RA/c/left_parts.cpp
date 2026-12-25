// 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA: how much of the regular right part can a left part w destroy?
// Start: w, then N copies of 11100, then 110 with C on the last cell. Reports halts and the largest fall of the regular length
// below its start, over V visits to fresh right cells.
//   g++ -O2 -o left_parts left_parts.cpp
//   ./left_parts random LEN N TRIALS V SEED      random w
//   ./left_parts all LEN N V                     every w of LEN cells
//   ./left_parts pump MAXU MAXY                  w = u^m y for all short u, y, with 48 and 96 cells of u
#include <algorithm>
#include <cstdio>
#include <cstdlib>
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
