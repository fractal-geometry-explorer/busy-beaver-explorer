// Extra cells in the left side at events (`Ev` of lean/StageReduction.lean); a test, not a proof.
// Mirrored table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---.
//
// stagerun/mleft_plain.aut:  left sides 0 (010|110|100|1010)* 1, no extra cell.
// stagerun/mleft_closed.aut: what visits in D and the pushes 010 and 1010 make of a plain left side with one extra cell.
// Automata read away from the event cell; line s: states after 0 and 1, -1 = not allowed; blank behind the end.
//
// mrare PLAIN CLOSED STEPS: the run from blank tape; is the left side in CLOSED, and at the rare events (Z empty, the
//   right side turns the head back before it has taken a unit) in PLAIN?
// mrare PLAIN CLOSED LEFT RIGHT STEPS: start in A on the first cell of RIGHT, LEFT read away from it; print the events
//   with the left side in CLOSED, and a halt.
//
// g++ -O2 -o mrare c/mrare.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef long long ll;

const int W[12] = {1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0}, D[12] = {1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 0},
          Q[12] = {1, 4, 2, 4, 0, 3, 0, 1, 2, 5, 2, 0};
const int S = 1 << 16;
char t[S];

std::vector<int> load(const char *name) {
  FILE *f = fopen(name, "r");
  if (!f) { printf("cannot read %s\n", name); exit(1); }
  std::vector<int> a;
  for (int x; fscanf(f, "%d", &x) == 1;) a.push_back(x);
  fclose(f);
  return a;
}

bool accepts(const std::vector<int> &a, int j, int lo) {
  int s = 0;
  for (lo -= a.size(); s >= 0 && j >= lo; j--) s = a[2 * s + t[j]];
  return s >= 0;
}

bool event(int j) {  // A on cell j is an event: 0 on it and left of it, then Z* 11 Q* 01
  static const int ld[9][2] = {{1, 2}, {3, 10}, {3, 5}, {10, 4}, {0, 10}, {6, 10}, {7, 9}, {8, 10}, {10, 5}};
  if (t[j] || t[j - 1]) return false;
  int s = 0;
  while (s < 9) s = ld[s][(int)t[++j]];
  return s == 9;
}

bool is(int j, const char *w) {
  for (; *w; w++, j++)
    if (t[j] != *w - '0') return false;
  return true;
}

int rare(int j) {  // 0 11, then Q = 1^w (1), 0 1^k (2) or 1 0 1^k (3), then 01 00
  if (!is(j, "011")) return 0;
  j += 3;
  int k = 1;
  if (is(j, "01010001")) k = 3, j += 8;
  else if (is(j, "0001")) k = 2, j += 4;
  while (is(j, "0101")) j += 4;
  return is(j, "0100") ? k : 0;
}

int main(int argc, char **argv) {
  if (argc != 4 && argc != 6) return puts("usage: mrare PLAIN CLOSED (STEPS | LEFT RIGHT STEPS)"), 1;
  auto plain = load(argv[1]), closed = load(argv[2]);
  bool run = argc == 4;
  ll steps = atoll(argv[argc - 1]), ev = 0, in = 0, n[4] = {}, ok[4] = {};
  int p = S / 2, st = run ? 1 : 0, lo = p;
  if (!run) {
    for (int i = 0; argv[3][i]; i++) t[lo = p - 1 - i] = argv[3][i] - '0';
    for (int i = 0; argv[4][i]; i++) t[p + i] = argv[4][i] - '0';
  }
  for (ll i = 0; i < steps; i++) {
    if (st == 0 && !t[p] && event(p)) {
      int k = rare(p);
      if (!run || k || i < 1000000 || i % 64 == 0) {
        bool c = accepts(closed, p - 1, lo);
        ev++, in += c;
        if (!run && c) printf("event with the left side in CLOSED at step %lld\n", i);
        n[k]++, ok[k] += accepts(plain, p - 1, lo);
      }
    }
    int k = 2 * st + t[p];
    if (k == 11) return printf("halt at step %lld\n", i), 0;
    t[p] = W[k], p += D[k], st = Q[k];
    lo = std::min(lo, p);
  }
  printf("%lld steps, no halt; events tested %lld, left side in CLOSED at %lld\n", steps, ev, in);
  for (int k = 1; k < 4; k++) printf("  rare events of kind %d: %lld, left side in PLAIN at %lld\n", k, n[k], ok[k]);
}
