// Which ends of the tape make 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC halt?  Puts N random lists of CNT numbers (1 to 12, number
// k = (110)^k 1010; every second list with forced classes mod 4 at the end) between a piece of the run's tape (400 cells
// left of the head, state C) and blank tape, runs each until it halts or leaves the piece on the left, and prints
// the last two numbers of the lists that halted.
//
// usage: g++ -O2 -o ends ends.cpp && ./ends 60000 8
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
static const int W[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 0}, {1, 0}, {9, 0}};
static const int D[6][2] = {{1, 1}, {1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {1, 1}};
static const int Q[6][2] = {{1, 4}, {2, 4}, {3, 1}, {0, 0}, {5, 2}, {9, 2}};
static const string LEFT =
    "0101110101111111010111011111111111101011101111111111110101110111111111111010111111101011111110101110"
    "1111111111110101110101110101110111111111111010111011111111111101011101011101011101111111111110101110"
    "1111111111110101110101110101111111010111011111111111101011111110101111111010111010111010111011111111"
    "1111010111011111111111101011111110101110101110101110111111111111010111010111010111011111111111101011";

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 60000;
  int cnt = argc > 2 ? atoi(argv[2]) : 8;
  if (cnt < 2 || cnt > 200) return 1;
  mt19937 rnd(5);
  map<pair<int, int>, pair<long, long>> ends;
  static unsigned char t[60000];
  for (long i = 0; i < N; i++) {
    int k = 0, prev = 0;
    string w;
    for (int j = 0; j < cnt; j++) {
      prev = k;
      k = 1 + rnd() % 12;
      if (i % 2 && j == cnt - 2) k = 2 + 4 * (rnd() % 3);
      if (i % 2 && j == cnt - 1) k = 1 + 4 * (rnd() % 3);
      for (int q = 0; q < k; q++) w += "110";
      w += "1010";
    }
    memset(t, 0, sizeof t);
    const int o = 20000, n0 = LEFT.size();
    for (int j = 0; j < n0; j++) t[o - n0 + j] = LEFT[j] - '0';
    for (size_t j = 0; j < w.size(); j++) t[o + j] = w[j] - '0';
    int x = o, s = 2, halted = 0;
    for (long n = 0; n < 500000 && x >= o - n0 + 30 && x < 59000; n++) {
      int a = t[x];
      if (s == 5 && !a) { halted = 1; break; }
      t[x] = W[s][a];
      int q = Q[s][a];
      x += D[s][a];
      s = q;
    }
    auto &e = ends[{prev, k}];
    e.first++;
    e.second += halted;
  }
  int bad = 0;
  for (auto &e : ends)
    if (e.second.second) {
      bad++;
      printf("last two numbers %d %d: %ld of %ld lists halt\n", e.first.first, e.first.second, e.second.second, e.second.first);
    }
  printf("%d of %zu endings ever halt\n", bad, ends.size());
}
