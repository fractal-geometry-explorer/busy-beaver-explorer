// Forget the list left of the head: whenever the map of lean/Three.lean needs a run from there, any run that orbit_shape allows
// may come (2, 5 or 8 ones, or the leftmost run with 3, 6 or 9).  Random plays from regular frames look for the risky
// move that a halt needs (halt_needs_risky).  A sample, trusted C++.
//   g++ -O3 -march=native -std=c++17 -o free_left free_left.cpp && ./free_left SEED CHANCE_OF_LEFTMOST FRAMES SECONDS
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <random>
#include <string>
using namespace std;
int main(int c, char **v) {
  if (c < 5) { fprintf(stderr, "free_left SEED CHANCE_OF_LEFTMOST FRAMES SECONDS\n"); return 2; }
  mt19937_64 dice(atoi(v[1])); const double leftmost = atof(v[2]); const int frames = atoi(v[3]);
  const auto t0 = chrono::steady_clock::now();
  long plays = 0, rare = 0, risky = 0; int shortest = 1 << 30; map<int, long> by_visits;
  while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < atof(v[4])) {
    plays++;
    deque<long> left; bool end = false; long last = 1; int visits = 0; string right;  // right: nearest cell last
    for (int i = 0; i < frames; i++) { right += string(2 + 3 * (dice() % 3), '0'); right += string(4 + 3 * (dice() % 4), '1'); }
    right += string(2 + 3 * (dice() % 3), '0');
    auto pop = [&]() -> long {
      if (!left.empty()) { long k = left.back(); left.pop_back(); return k; }
      if (end) return 0;
      if (dice() % 1000 < leftmost * 1000) { end = true; visits++; return 3 * (1 + dice() % 3); }
      return 2 + 3 * (dice() % 3);
    };
    for (int i = 0; i < 3000 && right.size() >= 6 && right.size() <= 3000 && last <= 3000; i++) {
      const size_t n = right.size(); const int w = 4 * (right[n-1] - '0') + 2 * (right[n-2] - '0') + right[n-3] - '0';
      if (w == 2 || (w == 6 && last > 1 && right[n-4] == '0') || (w == 3 && last == 3)) {
        risky++; by_visits[visits]++; if (i < shortest) shortest = i;
        break;
      }
      right.resize(n - 3);
      if (w == 0 || w == 4) { long k = pop(), m = pop(); right += string(last + 3, '1'); right += string(k, '0'); last = m + 2; }
      else if (w == 3) { right += string(last + 2, '0'); last = pop() + 2; }
      else if (w == 6) { rare++; right += '1'; right += string(last + 1, '0'); last = pop() + 2; }
      else if (w == 1 || w == 5) last += 3;
      else { left.push_back(last + 1); last = 1; }
      if (end && left.size() > 3 && dice() % 8 == 0) { left.pop_front(); end = false; }  // far from the end again
    }
  }
  printf("%ld plays, %ld moves 110, %ld risky moves; the shortest play had %d moves before one; by visits to the left end:", plays, rare, risky, shortest);
  int shown = 0; for (auto &x : by_visits) if (shown++ < 6) printf(" %d: %ld", x.first, x.second);
  puts("");
}
