/* Can a machine halt if one side of the tape is blank and the other side may be anything?  (tools/oneside/README.md)
 *   oneside FILE LIMIT SECONDS PART PARTS < sides      FILE: one machine per line.  Optional stdin: lines "machine side"; then only these.
 * Side R: the cell under the head and everything right of it are blank, the left side is free.  Side L: the mirror image.
 * 1. All free tapes at once: the head stands on a free cell it has never read, so all that matters is its state and the word on the known side.  Both values of the
 *    cell are followed, breadth first, until a halt or LIMIT different (state, word) pairs.  A stretch of more than 300,000 steps without a new free cell is dropped;
 *    after 2,000 of those the search stops.
 * 2. If that finds no halt: random free tapes of four kinds for SECONDS.
 * Output: machine side halt|none (state, word) pairs seen, depth reached, and for a halt the free tape, read outward from the head. */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
static int nx[6][2], wr[6][2], mv[6][2];
static uint64_t x = 88172645463325252ull;
static uint64_t rnd() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
static void load(const string &m, bool mirror) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *a = m.c_str() + 7 * s + 3 * b;
    nx[s][b] = a[0] == '-' ? -1 : a[2] - 'A';
    wr[s][b] = a[0] == '1';
    mv[s][b] = (a[1] == 'R') != mirror ? 1 : -1;
  }
}
struct Node { char state; string word; int parent; char cell; int depth; };
enum { SIZE = 400000, BASE = 3000 };
static char t[SIZE];
/* 1 halt, 0 dropped, 2 the head is on a new free cell (state and word changed) */
static int stretch(int &st, string &w, int cell) {
  int n = w.size(), hi = n + 1, p = 0;
  char *a = t + 8;
  memset(t, 0, n + 64);
  a[0] = cell;
  for (int i = 0; i < n; i++) a[1 + i] = w[i] - 48;
  for (long k = 0; k < 300000; k++) {
    if (p >= SIZE - 100) return 0;
    if (p >= hi) { memset(a + hi, 0, p + 40 - hi); hi = p + 40; }
    int b = a[p];
    if (nx[st][b] < 0) return 1;
    a[p] = wr[st][b]; p += mv[st][b]; st = nx[st][b];
    if (p < 0) {
      while (hi > 0 && !a[hi - 1]) hi--;
      w.clear();
      for (int i = 0; i < hi; i++) w += char(48 + a[i]);
      return 2;
    }
  }
  return 0;
}
static bool all(size_t limit, string &tape, size_t &seen, int &depth) {
  vector<Node> q;
  unordered_set<string> have;
  int st = 0;
  string w;
  seen = 0; depth = 0;
  int r = stretch(st, w, 0);
  if (r == 1) { tape = ""; return true; }
  if (r == 2) q.push_back({(char)st, w, -1, 0, 0});
  long dropped = 0;
  for (size_t i = 0; i < q.size() && q.size() < limit && dropped < 2000; i++) for (int c = 0; c < 2; c++) {
    st = q[i].state; w = q[i].word;
    r = stretch(st, w, c);
    if (r == 1) {
      tape = char(48 + c);
      for (int j = i; q[j].parent >= 0; j = q[j].parent) tape = char(48 + q[j].cell) + tape;
      seen = q.size(); depth = tape.size();
      return true;
    }
    dropped += r == 0;
    if (r == 2 && have.insert(char('A' + st) + w).second) q.push_back({(char)st, w, (int)i, (char)c, q[i].depth + 1});
  }
  seen = q.size(); depth = q.empty() ? 0 : q.back().depth;
  return false;
}
static bool random_tapes(double seconds, string &tape) {
  static char free_[BASE];
  clock_t t0 = clock();
  int hi = 0;
  memset(t, 0, sizeof t); /* phase 1 leaves cells behind */
  while (double(clock() - t0) / CLOCKS_PER_SEC < seconds) {
    memset(t, 0, BASE + hi + 100);
    int mode = rnd() % 4, q = 30 + rnd() % 196, per = 1 + rnd() % 9;
    char P[10], cur = 0;
    for (int i = 0; i < per; i++) P[i] = rnd() & 1;
    for (int i = BASE - 1; i >= BASE - 1200; i--) {
      bool hit = (int)(rnd() % 256) < q;
      if (mode == 0) t[i] = hit;
      else if (mode == 1) { cur ^= hit; t[i] = cur; }
      else if (mode == 2) t[i] = rnd() % 24 ? P[(BASE - i) % per] : rnd() & 1;
      else { t[i] = t[i + 1] ^ hit; if (rnd() % 40 == 0) t[i] ^= 1; }
    }
    memcpy(free_, t, BASE);
    int p = BASE, st = 0, low = BASE;
    hi = 0;
    for (long k = 0, cap = rnd() % 20 ? 200000 : 5000000; k < cap && p > BASE - 1190 && p < SIZE - 2; k++) {
      if (p < low) low = p;
      if (p - BASE > hi) hi = p - BASE;
      int b = t[p];
      if (nx[st][b] < 0) { tape.clear(); for (int i = BASE - 1; i >= low; i--) tape += char(48 + free_[i]); return true; }
      t[p] = wr[st][b]; p += mv[st][b]; st = nx[st][b];
    }
  }
  return false;
}
int main(int c, char **v) {
  if (c < 6) return 2;
  ifstream f(v[1]);
  set<string> only;
  string m, s;
  while (cin >> m >> s) only.insert(m + s);
  int k = 0;
  while (f >> m) for (char side : {'R', 'L'}) {
    if (only.size() && !only.count(m + side)) continue;
    if (k++ % atoi(v[5]) != atoi(v[4])) continue;
    load(m, side == 'L');
    string tape;
    size_t seen;
    int depth;
    bool halt = all(atol(v[2]), tape, seen, depth);
    if (!halt && atof(v[3]) > 0) halt = random_tapes(atof(v[3]), tape);
    printf("%s %c %s %zu %d %s\n", m.c_str(), side, halt ? "halt" : "none", seen, depth, halt ? (tape.empty() ? "-" : tape.c_str()) : "");
    fflush(stdout);
  }
}
