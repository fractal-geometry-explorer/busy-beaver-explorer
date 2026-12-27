// Counts the two moves that can prepare a halt (Risky in lean/Three.lean) in the real run.  Trusted C++.
//   g++ -O3 -march=native -std=c++17 -o risky risky.cpp && ./risky SECONDS [STATE]
// STATE 0 = A (this machine), 3 = D and 2 = C (the two machines that share its table)
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef unsigned long long u;
struct Run { long gap, ones; };
static vector<Run> right_;     // nearest run last: gap blanks, then ones
static vector<long> left_;     // nearest run last
static int cell() {
  if (right_.empty()) return 0;
  Run &r = right_.back();
  if (r.gap) { r.gap--; return 0; }
  if (--r.ones == 0) right_.pop_back();
  return 1;
}
static void ones(long n) {
  if (right_.size() && right_.back().gap == 0) right_.back().ones += n; else right_.push_back({0, n});
}
static void blanks(long n) { if (right_.size()) right_.back().gap += n; }
static long pop() { if (left_.empty()) return 0; long k = left_.back(); left_.pop_back(); return k; }
int main(int c, char **v) {
  if (c < 2) { fprintf(stderr, "risky SECONDS [STATE]\n"); return 2; }
  double seconds = atof(v[1]); int state = c > 2 ? atoi(v[2]) : 0;
  long last; u steps, moves = 0, harmless = 0, risky110 = 0, risky011 = 0;
  if (state == 0) { last = 2; steps = 21; right_.push_back({3, 1}); }
  else if (state == 2) { last = 2; steps = 13; right_.push_back({0, 5}); }
  else { last = 1; steps = 11; left_.push_back(3); }
  auto t0 = chrono::steady_clock::now();
  bool halted = false;
  for (;;) {
    if ((++moves & 0xffffff) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > seconds) break;
    int x = cell(), y = cell(), z = cell(), w = 4 * x + 2 * y + z;
    long next1 = right_.size() && right_.back().gap == 0 ? right_.back().ones : 0;  // ones that start in the fourth cell
    if (w == 0 || w == 4) { long k = pop(), m = pop(); steps += 3 * k + last + 8; ones(last + 3); blanks(k); last = m + 2; }
    else if (w == 3) { risky011 += next1 == 1; steps += 3 * last + 9; blanks(last + 2); last = pop() + 2; }
    else if (w == 6) { if (!next1) (last == 1 ? harmless : risky110)++; steps += 3 * last + 9; ones(1); blanks(last + 1); last = pop() + 2; }
    else if (w == 1 || w == 5) { last += 3; steps += 3; }
    else if (w == 7) { left_.push_back(last + 1); last = 1; steps += 3; }
    else { halted = true; break; }
  }
  printf("%s after %llu steps, %llu moves; single 1 made: harmless %llu, risky 110 %llu, risky 011 %llu\n",
         halted ? "HALT" : "no halt", steps, moves, harmless, risky110, risky011);
}
