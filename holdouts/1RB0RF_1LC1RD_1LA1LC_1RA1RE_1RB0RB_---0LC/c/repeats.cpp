// The map of lean/Three.lean on the real run.  After every trip that reached the left end it prints how many of the rare
// moves (110 and 011) the trip made, how many runs at least stood left of the head at one of them, how many frames right of the
// head are not regular (1^(3j+4) 0^(3r+2)), and how many different words of 8 frames stand there.  Trusted C++.
//   g++ -O3 -march=native -std=c++17 -o repeats repeats.cpp && ./repeats MOVES [STATE]
// STATE 0 = A (this machine), 3 = D and 2 = C (the two machines that share its table)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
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
  if (c < 2) { fprintf(stderr, "repeats MOVES [STATE]\n"); return 2; }
  const long limit = atof(v[1]); const int state = c > 2 ? atoi(v[2]) : 0;
  long last = 2, r110 = 0, r011 = 0, trips = 0, quiet = 0, nearest = 1L << 40;
  if (state == 0) right_.push_back({3, 1}); else if (state == 2) right_.push_back({0, 5}); else { last = 1; left_.push_back(3); }
  for (long moves = 0; moves < limit; moves++) {
    if (++quiet == 5000 && r110 + r011) {              // no rare move for 5000 moves: the trip has left the left end
      size_t odd = 0; for (size_t i = 0; i + 1 < right_.size(); i++) odd += right_[i].ones % 3 != 1 || right_[i].ones < 4 || right_[i].gap % 3 != 2;
      set<vector<long>> words; const size_t n = right_.size();
      for (size_t i = 0; i + 8 <= n; i++) {
        vector<long> w; for (size_t j = i; j < i + 8; j++) { w.push_back(right_[j].gap); w.push_back(right_[j].ones); }
        words.insert(w);
      }
      printf("trip %ld, move %ld: 110 %ld, 011 %ld, runs left at least %ld; frames right %zu, not regular %zu, different words of 8 frames %zu\n", ++trips, moves, r110, r011, nearest, n, odd, words.size());
      r110 = r011 = 0; nearest = 1L << 40;
    }
    const long depth = left_.size();
    const int x = cell(), y = cell(), z = cell(), w = 4 * x + 2 * y + z;
    if (w == 0 || w == 4) { long k = pop(), m = pop(); ones(last + 3); blanks(k); last = m + 2; }
    else if (w == 3) { r011++; quiet = 0; nearest = min(nearest, depth); blanks(last + 2); last = pop() + 2; }
    else if (w == 6) { r110++; quiet = 0; nearest = min(nearest, depth); ones(1); blanks(last + 1); last = pop() + 2; }
    else if (w == 1 || w == 5) last += 3;
    else if (w == 7) { left_.push_back(last + 1); last = 1; }
    else { printf("HALT at move %ld\n", moves); return 0; }
  }
}
