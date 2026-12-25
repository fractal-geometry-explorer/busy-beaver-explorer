// Tapes made of the words b = 1111110 and c = 111110: LEFT END + words, head in state E on the last cell of the left half, + words.
//   g++ -O2 -o word_tapes c/word_tapes.cpp
//   ./word_tapes all N M STEPS                every word string with N words on the left and up to M on the right, for three left ends
//   ./word_tapes random TRIES MAX STEPS SEED  random: 4 to MAX words on the left, up to MAX on the right
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using namespace std;
static const char *TM = "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB";
static const char *ENDS[3] = {"101", "111111", "1111111111101"};
static int W[6][2], D[6][2], Q[6][2];
static vector<unsigned char> t(1 << 24);

static bool halts(const string &l, const string &r, long steps) {
  long o = t.size() / 2, p = o - 1, lo = o - l.size(), hi = o + r.size();
  for (size_t i = 0; i < l.size(); i++) t[lo + i] = l[i] - '0';
  for (size_t i = 0; i < r.size(); i++) t[o + i] = r[i] - '0';
  int q = 4;
  bool h = false;
  for (long s = 0; s < steps; s++) {
    int b = t[p];
    if (Q[q][b] < 0) { h = true; break; }
    t[p] = W[q][b], p += D[q][b], q = Q[q][b];
    if (p < lo) lo = p;
    if (p > hi) hi = p;
    if (lo < 9 || hi > (long)t.size() - 9) { puts("tape too small"); exit(1); }
  }
  memset(&t[lo], 0, hi - lo + 1);
  return h;
}

int main(int argc, char **argv) {
  for (int q = 0; q < 6; q++)
    for (int b = 0; b < 2; b++) {
      const char *x = TM + 7 * q + 3 * b;
      W[q][b] = x[0] == '1', D[q][b] = x[1] == 'R' ? 1 : -1, Q[q][b] = x[0] == '-' ? -1 : x[2] - 'A';
    }
  auto words = [](unsigned long bits, int n) {
    string s;
    for (int i = 0; i < n; i++) s += bits >> i & 1 ? "1111110" : "111110";
    return s;
  };
  if (argc >= 5 && !strcmp(argv[1], "all")) {
    int n = atoi(argv[2]), m = atoi(argv[3]);
    for (auto e : ENDS) {
      long tot = 0, h = 0;
      for (int x = 0; x < 1 << n; x++)
        for (int k = 0; k <= m; k++)
          for (int y = 0; y < 1 << k; y++) tot++, h += halts(e + words(x, n), words(y, k), atol(argv[4]));
      printf("left end %s, %d words on the left: %ld of %ld halt\n", e, n, h, tot);
    }
  } else if (argc >= 6 && !strcmp(argv[1], "random")) {
    mt19937_64 g(atol(argv[5]));
    int mx = atoi(argv[3]);
    for (auto e : ENDS) {
      long tot = atol(argv[2]), h = 0;
      for (long i = 0; i < tot; i++) {
        string l = words(g(), 4 + g() % (mx - 3)), r = words(g(), g() % (mx + 1));
        h += halts(e + l, r, atol(argv[4]));
      }
      printf("left end %s, random words: %ld of %ld halt\n", e, h, tot);
    }
  } else puts("see the top of the file");
}
