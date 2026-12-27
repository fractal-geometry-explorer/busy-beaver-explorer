// fives LISTS N [SEED]: one visit of 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA from a list 5^n X.
//
// The head starts in F on the blank left of 0-separated blocks of ones: n blocks of five, then a random list X (odd
// blocks of at least 5, the first not 5, then one even block of at least 2). The visit ends when the head is in F on a
// fresh blank at the left end again. For n = N .. N+7 the result is compared with that of n-2. It is either
//     5^(n+g) X'                                       ("plain"; X' does not start with 5)
//  or 9 5 11 9 5 9 5 7, 11^M, Y  with 2M = n + c       ("reset"),
// and the program counts the lists X for which g, X', c, Y or the kind of the result depend on more than n mod 2.
// It also looks at the tape left of the head during these visits, right of the first 20 fives, at every step to the
// right: a "00" there, once 7 more cells stand between it and the head, must be followed by 1011011.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> List;

static const char *TM = "1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA";
static const List FRONT = {9, 5, 11, 9, 5, 9, 5, 7};
static int wr[6][2], mv[6][2], nx[6][2];
static unsigned char tape[1 << 16];
static const int LEFT = 1000;
static long checked, broken;

// One visit; false if the machine halts first.
static bool visit(List &l) {
  memset(tape, 0, sizeof tape);
  int q = LEFT + 1;
  for (int k : l) {
    memset(tape + q, 1, k);
    q += k + 1;
  }
  int p = LEFT, lo = p, hi = q, s = 5;
  for (;;) {
    int c = tape[p];
    if (nx[s][c] < 0) return false;
    tape[p] = wr[s][c];
    int m = mv[s][c];
    s = nx[s][c];
    p += m;
    hi = max(hi, p);
    if (m > 0 && p - 9 > LEFT + 120 && !tape[p - 9] && !tape[p - 8]) {
      checked++;
      if (memcmp(tape + p - 7, "\1\0\1\1\0\1\1", 7)) broken++;
    }
    if (p < lo) {
      lo = p;
      if (s == 5) break;
    }
  }
  while (!tape[hi]) hi--;
  l.clear();
  int run = 0;
  for (int i = p + 1; i <= hi + 1; i++) {
    if (tape[i]) run++;
    else l.push_back(run), run = 0;
  }
  return true;
}

struct Result {
  int kind, shift;  // kind 0 plain, 1 reset, 2 anything else; shift is g or c
  List rest;
  bool operator==(const Result &o) const { return kind == o.kind && shift == o.shift && rest == o.rest; }
};

static Result read(const List &l, int n) {
  size_t k = 0;
  if (l[0] == 5) {
    while (k < l.size() && l[k] == 5) k++;
    return {0, (int)k - n, List(l.begin() + k, l.end())};
  }
  if (l.size() <= FRONT.size() || !equal(FRONT.begin(), FRONT.end(), l.begin())) return {2, 0, l};
  k = FRONT.size();
  while (k < l.size() && l[k] == 11) k++;
  return {1, 2 * (int)(k - FRONT.size()) - n, List(l.begin() + k, l.end())};
}

int main(int argc, char **argv) {
  if (argc < 3) return puts("usage: fives LISTS N [SEED]"), 1;
  int lists = atoi(argv[1]), first = atoi(argv[2]);
  mt19937 rnd(argc > 3 ? atoi(argv[3]) : 1);
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *r = TM + 7 * s + 3 * b;
      wr[s][b] = r[0] - '0', mv[s][b] = r[1] == 'R' ? 1 : -1, nx[s][b] = r[0] == '-' ? -1 : r[2] - 'A';
    }
  map<int, long> shifts[2];
  long halts = 0, other = 0, differ = 0;
  for (int i = 0; i < lists; i++) {
    int blocks = rnd() % 3 ? rnd() % 6 : rnd() % 17, mode = rnd() % 4;
    List x;
    for (int j = 0; j < blocks; j++) {
      int k = 5, stop = mode == 0 ? 2 : mode == 1 ? 3 : 5;
      while (k < 31 && rnd() % stop) k += 2;
      if (mode == 0 && rnd() % 2) k = 5;
      if (mode == 3) k = 5 + 2 * (rnd() % 3);
      x.push_back(k);
    }
    x.push_back(2 + 2 * (rnd() % 10));
    if (x[0] == 5) x[0] = 7;
    Result seen[2];
    for (int d = 0; d < 8; d++) {
      int n = first + d;
      List l(n, 5);
      l.insert(l.end(), x.begin(), x.end());
      if (!visit(l)) { halts++; break; }
      Result r = read(l, n);
      if (r.kind == 2) { other++; break; }
      if (d < 2) seen[d] = r, shifts[r.kind][r.shift]++;
      else if (!(r == seen[d % 2])) { differ++; break; }
    }
  }
  printf("%d lists, n = %d..%d: %ld halt, %ld other results, %ld depend on more than n mod 2\n", lists, first, first + 7,
         halts, other, differ);
  for (int k = 0; k < 2; k++) {
    printf(k ? "reset, c:" : "plain, g:");
    for (auto &e : shifts[k]) printf(" %d (%ld)", e.first, e.second);
    puts("");
  }
  printf("00 left of the head: %ld seen, %ld not followed by 1011011\n", checked, broken);
}
