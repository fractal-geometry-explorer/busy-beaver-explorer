// The refined pair of patterns for the two sides of the tape at an event (`Ev` of lean/StageReduction.lean), refuted:
// a member halts (c/mrare.cpp).  Mirrored table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---.
//
// Both patterns are automata read away from the event cell (stagerun/mpair_left.aut, stagerun/mpair_right.aut): line s
// holds the states after reading 0 and 1 in state s, -1 = not allowed; start in state 0; a side is in its pattern if
// the automaton can read it with the blank tape behind it.
// Left:  0 (010|110|100|1010)* 1 with at most one extra cell between two items.
//
// part 1: the run from blank tape: at how many events is each side in its pattern?
// part 2: random members, left and right drawn independently: does one halt, does it come back to the pair, and is a
//         side outside its pattern at an event on the way?
//
// g++ -O2 -o mpair_aut c/mpair_aut.cpp && ./mpair_aut stagerun/mpair_left.aut stagerun/mpair_right.aut STEPS MEMBERS LIMIT
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
typedef long long ll;

const int W[12] = {1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0}, D[12] = {1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 0},
          Q[12] = {1, 4, 2, 4, 0, 3, 0, 1, 2, 5, 2, 0};
const int S = 1 << 16;
char t[S];
std::mt19937_64 rng(1);

struct Aut {
  std::vector<int> to[2], dist;  // dist: cells to a state in which the blank tape can follow (-1: none)
  std::vector<bool> blank;
  Aut(const char *name) {
    FILE *f = fopen(name, "r");
    if (!f) { printf("cannot read %s\n", name); exit(1); }
    for (int a, b; fscanf(f, "%d %d", &a, &b) == 2;) to[0].push_back(a), to[1].push_back(b);
    fclose(f);
    int n = to[0].size();
    for (int s = 0; s < n; s++) {
      int x = s;
      for (int i = 0; i <= n && x >= 0; i++) x = to[0][x];
      blank.push_back(x >= 0), dist.push_back(x >= 0 ? 0 : n + 1);
    }
    for (int i = 0; i < n; i++)
      for (int s = 0; s < n; s++)
        for (int c = 0; c < 2; c++)
          if (to[c][s] >= 0) dist[s] = std::min(dist[s], dist[to[c][s]] + 1);
  }
  bool ok(int j, int dir, int end) const {
    int s = 0;
    for (; s >= 0 && j != end + dir; j += dir) s = to[(int)t[j]][s];
    return s >= 0 && blank[s];
  }
  std::string draw() const {  // random walk of a random length, then the shortest way to an end
    std::string r;
    int s = 0;
    for (int n = rng() % 60; n > 0; n--) {
      int c = rng() & 1;
      if (to[c][s] < 0 || dist[to[c][s]] > (int)dist.size()) c ^= 1;
      if (to[c][s] < 0 || dist[to[c][s]] > (int)dist.size()) break;
      r += '0' + c, s = to[c][s];
    }
    while (dist[s]) {
      int c = to[0][s] < 0 || dist[to[0][s]] != dist[s] - 1;
      r += '0' + c, s = to[c][s];
    }
    return r;
  }
};

bool event(int j) {  // A on cell j is an event: 0 on it and left of it, then Z* 11 Q* 01
  static const int ld[9][2] = {{1, 2}, {3, 10}, {3, 5}, {10, 4}, {0, 10}, {6, 10}, {7, 9}, {8, 10}, {10, 5}};
  if (t[j] || t[j - 1]) return false;
  int s = 0;
  while (s < 9) s = ld[s][(int)t[++j]];
  return s == 9;
}

int main(int argc, char **argv) {
  if (argc < 6) return puts("usage: mpair_aut LEFT RIGHT STEPS MEMBERS LIMIT"), 1;
  Aut L(argv[1]), R(argv[2]);
  ll steps = atoll(argv[3]), members = atoll(argv[4]), limit = atoll(argv[5]);
  int p = S / 2, st = 1, lo = p, hi = p;
  ll ev = 0, okL = 0, okR = 0, firstL = -1, lastR = -1;
  for (ll n = 0; n < steps; n++) {
    if (st == 0 && event(p) && (n < 1000000 || rng() % 64 == 0)) {
      bool a = L.ok(p - 1, -1, std::min(lo, p - 1)), b = R.ok(p, 1, std::max(hi, p));
      ev++, okL += a, okR += b;
      if (!a && firstL < 0) firstL = n;
      if (!b) lastR = n;
    }
    int k = 2 * st + t[p];
    if (k == 11) return printf("halt at step %lld\n", n), 0;
    t[p] = W[k], p += D[k], st = Q[k];
    lo = std::min(lo, p), hi = std::max(hi, p);
  }
  printf("run: %lld steps, %lld events tested (all in the first 10^6 steps, 1 in 64 later)\n", steps, ev);
  printf("  left in the pattern %lld (first outside: step %lld), right %lld (last outside: step %lld)\n", okL, firstL, okR,
         lastR);
  ll drawn = 0, halts = 0, none = 0, longest = 0, outL = 0, outR = 0, firstR = 0;
  while (drawn < members) {
    std::string l = L.draw(), r = R.draw();
    memset(t, 0, S);
    p = S / 2, st = 0;
    for (size_t j = 0; j < l.size(); j++) t[p - 1 - j] = l[j] - '0';
    for (size_t j = 0; j < r.size(); j++) t[p + j] = r[j] - '0';
    lo = p - 1 - l.size(), hi = p + r.size();
    if (!L.ok(p - 1, -1, lo) || !R.ok(p, 1, hi)) return puts("generator and test disagree"), 1;
    drawn++;
    bool back = false, halt = false, a = false, b = false;
    for (ll n = 0; n < limit; n++) {
      if (n && st == 0 && event(p)) {
        bool x = L.ok(p - 1, -1, lo), y = R.ok(p, 1, hi);
        firstR += !y && !a && !b;
        a |= !x, b |= !y;
        if (x && y) { back = true, longest = std::max(longest, n); break; }
      }
      int k = 2 * st + t[p];
      if (k == 11) { halt = true; break; }
      t[p] = W[k], p += D[k], st = Q[k];
      if (p < lo + 8 || p > hi - 8) lo = std::min(lo, p), hi = std::max(hi, p);
      if (p < 64 || p > S - 64) return puts("tape too short"), 1;
    }
    halts += halt, none += !back && !halt, outL += a, outR += b;
  }
  printf("members: %lld drawn, %lld halt, %lld neither halt nor come back within %lld steps, longest way back %lld\n",
         members, halts, none, limit, longest);
  printf("  on the way back: left outside its pattern at an event for %lld members, right for %lld (%lld of them before the left)\n", outL,
         outR, firstR);
}
