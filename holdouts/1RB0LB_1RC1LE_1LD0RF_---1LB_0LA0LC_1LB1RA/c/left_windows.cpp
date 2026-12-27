// How deep a random right part disturbs the ordered left end.
// usage: left_windows D CELLS SECONDS SEED
// The first D cells (to the next letter) of the real tape at visit 8,000 to a new left cell, then CELLS cells of random letters 100, 1010,
// 1110, are run for 100 visits.  The first 31 cells from the left end and the state, taken whenever the head leaves these cells to the
// right, are compared with those of the real tape.  Counts the trials in which a new one comes up, and those that halt.
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
static const char *TM[6][2] = {{"1RB", "0LB"}, {"1RC", "1LE"}, {"1LD", "0RF"}, {"", "1LB"}, {"0LA", "0LC"}, {"1LB", "1RA"}};
static int wr[12], mv[12], to[12];
static const int K = 30;
enum { RAN, HALT, NEW };
static int run(const string &x, unordered_set<string> &seen, bool learn) {
  const int visits = 100, off = 3 * visits + 60;
  vector<unsigned char> t(off + x.size() + 6000, 0);
  for (size_t i = 0; i < x.size(); i++) t[off + i] = x[i] - '0';
  long p = off - 1, lo = p, end = t.size() - 1;
  int q = 4;
  for (int v = 0; v < visits && p < end;) {
    int i = 2 * q + t[p];
    if (to[i] < 0) return HALT;
    t[p] = wr[i], p += mv[i], q = to[i];
    if (p < lo) lo = p, v += q == 4;
    else if (mv[i] > 0 && v > 1 && p == lo + K + 1) {
      string k((char *)&t[lo], K + 1);
      k += 'A' + q;
      if (learn) seen.insert(k);
      else if (!seen.count(k)) return NEW;
    }
  }
  return RAN;
}
int main(int argc, char **argv) {
  if (argc < 5) return 1;
  int D = atoi(argv[1]), cells = atoi(argv[2]);
  double sec = atof(argv[3]);
  mt19937_64 g(atoll(argv[4]));
  for (int i = 0; i < 12; i++) {
    const char *e = TM[i / 2][i % 2];
    wr[i] = *e ? e[0] - '0' : 0, mv[i] = *e && e[1] == 'R' ? 1 : -1, to[i] = *e ? e[2] - 'A' : -1;
  }
  vector<unsigned char> t(400000, 0);
  long p = 200000, lo = p;
  for (int q = 0, v = 0; v < 8000;) {
    int i = 2 * q + t[p];
    t[p] = wr[i], p += mv[i], q = to[i];
    if (p < lo) lo = p, v += q == 4;
  }
  while (!t[lo]) lo++;
  string real((char *)&t[lo], 1600);
  for (char &c : real) c += '0';
  auto cut = [&](int n) { int i = 0; while (i < n) i += real[i + 1] == '0' && real[i + 2] == '0' ? 3 : 4; return real.substr(0, i); };
  unordered_set<string> seen;
  run(cut(1500), seen, true);
  size_t known = seen.size();
  long count[3] = {0, 0, 0}, n = 0;
  auto t0 = chrono::steady_clock::now();
  for (; chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec; n++) {
    string x = cut(D);
    size_t len = x.size() + cells;
    int share = 1 + g() % 7;
    while (x.size() < len) x += (int)(g() % 8) < share ? "100" : g() & 1 ? "1010" : "1110";
    count[run(x, seen, false)]++;
  }
  printf("D %d: %zu real windows; %ld trials, a new window in %ld, a halt before that in %ld\n", D, known, n, count[NEW], count[HALT]);
}
