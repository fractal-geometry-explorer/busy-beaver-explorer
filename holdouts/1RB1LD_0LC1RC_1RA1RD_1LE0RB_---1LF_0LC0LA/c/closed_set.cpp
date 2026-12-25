// Random test of a set of tapes that no visit to the left end was seen to leave.
//
// A list (k1, ..., kn) stands for the tape 0^inf F>0 1^k1 0 1^k2 0 ... 1^kn 0^inf, all k odd and
// at least 5 except the last, which is even. A list is in the set if
//   it starts with at least 108 fives, or
//   it starts with 98 to 107 fives and the rest, put behind 40 to 49 fives instead, keeps at
//     least 40 fives at the front until a visit leaves none or at least 50, or
//   it starts with one of the fixed fronts: the images of (9,5,11,9,5,9,5,7,11^41,...) up to the
//     first that starts with 108 fives.
//
//   g++ -O2 -o closed_set closed_set.cpp && ./closed_set [seconds] [seed]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <random>
#include <set>
#include <vector>
using namespace std;
typedef vector<int> List;
static const char *TABLE = "1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA";
static const int LEAST = 98, MARGIN = 10, ELEVENS = 41, UNTOUCHED = 8, MODEL = 40;
static int wr[6][2], mv[6][2], nx[6][2];
static unsigned char tape[1 << 18];

static int fives(const List &l) {
  int n = 0;
  while (n < (int)l.size() && l[n] == 5) n++;
  return n;
}

// The list at the next visit to a fresh left cell in state F; false if the machine halts first.
static bool visit(const List &l, List &out) {
  const int base = 1 << 16;
  int hi = base, lo = base - 1, p = base - 1, s = 5;
  for (int k : l) {
    for (int i = 0; i < k; i++) tape[hi++] = 1;
    hi++;
  }
  bool halted = false;
  while (true) {
    int b = tape[p];
    if (nx[s][b] < 0) { halted = true; break; }
    tape[p] = wr[s][b];
    p += mv[s][b];
    s = nx[s][b];
    if (p > hi) hi = p;
    if (p < lo) {
      lo = p;
      if (s == 5) break;
    }
  }
  out.clear();
  for (int q = lo + 1, run = 0; q <= hi + 1; q++) {
    if (tape[q]) { run++; continue; }
    out.push_back(run);
    run = 0;
  }
  while (!out.empty() && !out.back()) out.pop_back();
  for (int i = lo - 3; i <= hi + 3; i++) tape[i] = 0;
  return !halted;
}

static bool isList(const List &l) {
  if (l.empty() || l.back() % 2) return false;
  for (size_t j = 0; j + 1 < l.size(); j++)
    if (l[j] < 5 || l[j] % 2 == 0) return false;
  return true;
}

static set<List> fronts;

static bool makeFronts() {
  List l = {9, 5, 11, 9, 5, 9, 5, 7}, o;
  l.insert(l.end(), ELEVENS + UNTOUCHED, 11);
  l.push_back(9);
  l.push_back(2);
  while (fives(l) < LEAST + MARGIN) {
    size_t i = l.size() - 2, left = 0;
    while (i > 0 && l[i - 1] == 11) i--, left++;
    if (left < (size_t)UNTOUCHED) return false;
    fronts.insert(List(l.begin(), l.end() - UNTOUCHED - 2));
    if (!visit(l, o)) return false;
    l = o;
  }
  return true;
}

static bool inSet(const List &l) {
  if (!isList(l)) return false;
  int n = fives(l);
  if (n >= LEAST + MARGIN) return true;
  for (const List &f : fronts)
    if (f.size() < l.size() && equal(f.begin(), f.end(), l.begin())) return true;
  if (n < LEAST) return false;
  List x(MODEL + n - LEAST, 5), o;
  x.insert(x.end(), l.begin() + n, l.end());
  for (int z = 0; z < 200; z++) {
    if (!visit(x, o)) return false;
    int e = fives(o);
    if (e == 0 || e >= MODEL + MARGIN) return true;
    if (e < MODEL) return false;
    x = o;
  }
  return true;
}

int main(int argc, char **argv) {
  double seconds = argc > 1 ? atof(argv[1]) : 60;
  mt19937 rnd(argc > 2 ? atoi(argv[2]) : 1);
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *p = TABLE + 7 * s + 3 * b;
      nx[s][b] = *p == '-' ? -1 : p[2] - 'A';
      wr[s][b] = p[0] == '1';
      mv[s][b] = p[1] == 'R' ? 1 : -1;
    }
  if (!makeFronts()) { puts("no fronts"); return 1; }
  printf("%zu fronts\n", fronts.size());

  // the real run, 60 million steps
  {
    int p = 1 << 17, s = 0, lo = p, hi = p;
    long visits = 0, inside = 0, lastOut = -1;
    for (long i = 0; i < 60000000; i++) {
      int b = tape[p];
      tape[p] = wr[s][b];
      p += mv[s][b];
      s = nx[s][b];
      if (p > hi) hi = p;
      if (p < lo) {
        lo = p;
        if (s != 5) continue;
        List l;
        for (int q = lo + 1, run = 0; q <= hi + 1; q++) {
          if (tape[q]) { run++; continue; }
          l.push_back(run);
          run = 0;
        }
        while (!l.empty() && !l.back()) l.pop_back();
        // inSet uses the same tape, so save and restore it
        vector<unsigned char> save(tape + lo - 1, tape + hi + 2);
        fill(tape + lo - 1, tape + hi + 2, 0);
        bool in = inSet(l);
        copy(save.begin(), save.end(), tape + lo - 1);
        visits++;
        if (in) inside++; else lastOut = i + 1;
      }
    }
    printf("real run: %ld visits, %ld in the set, last one outside at step %ld\n", visits, inside, lastOut);
    fill(tape, tape + (1 << 18), 0);
  }

  long moves = 0, left = 0;
  for (clock_t t0 = clock(); double(clock() - t0) / CLOCKS_PER_SEC < seconds;) {
    List l(LEAST + rnd() % (3 * MARGIN), 5), o;
    int width = 2 + rnd() % 8;
    for (int m = rnd() % 8; m > 0; m--) l.push_back(5 + 2 * (rnd() % width));
    l.push_back(2 + 2 * (rnd() % 8));
    if (!inSet(l)) continue;
    for (int k = 0; k < 60; k++, l = o) {
      moves++;
      if (!visit(l, o) || !inSet(o)) { left++; break; }
    }
  }
  printf("%ld random moves from the set, %ld left it\n", moves, left);
  return left > 0;
}
