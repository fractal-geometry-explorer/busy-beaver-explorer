// The run from blank tape by the fourteen rules of lean/Lists.lean, on two stacks of numbers.
// usage: lists STEPS   prints the rules used, the steps they stand for, sweeps, and the visits to the left end.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
#include <algorithm>
using u64 = unsigned long long;
struct Side {  // back() is the block nearest the head; an empty list reads as 0
  std::vector<int> v;
  int pop() { if (v.empty()) return 0; int a = v.back(); v.pop_back(); return a; }
  void push(int a) { v.push_back(a); }
  void bump(int k) { if (v.empty()) v.push_back(k); else v.back() += k; }
};
int main(int argc, char **argv) {
  u64 limit = argc > 1 ? (u64)atof(argv[1]) : 1000000000ULL;
  Side l, r;
  char q = 'A';
  u64 n = 0, rules = 0, cross = 0, turns = 0, empty = 0, visits = 0;
  std::map<int, u64> back;
  int run = 0;
  while (n < limit) {
    rules++;
    if (q == 'A') {
      int a = r.pop();
      if (a) { l.bump(a - 1); l.push(1); n += 5 * (a - 1) + 2; cross++; continue; }
      turns++; run = 0;
      l.bump(1); n += 2;
      int b = r.pop();
      if (b) { r.push(b - 1); r.push(0); q = 'E'; } else { r.bump(1); q = 'C'; }
      continue;
    }
    if (l.v.empty()) empty++;
    int m = l.pop();
    run++;
    if (q == 'C') {
      switch (m) {
        case 0: printf("HALT after %llu steps\n", n); return 0;
        case 1: r.bump(2); q = 'E'; n += 2; break;
        case 2: r.bump(3); n += 3; break;
        case 3: r.bump(1); r.push(0); l.bump(2); q = 'E'; n += 6; break;
        case 4: r.bump(2); r.push(1); l.bump(1); q = 'A'; n += 7; break;
        case 5: r.bump(2); r.push(0); r.push(0); r.push(0); l.bump(1); q = 'E'; n += 7; break;
        case 6: r.bump(1); for (int i = 0; i < 5; i++) r.push(0); l.bump(1); q = 'E'; n += 22; break;
        default: r.bump(1); r.push(4); l.push(m - 6); n += 32;
      }
    } else {
      switch (m) {
        case 0: l.bump(1); q = 'A'; n += 1; break;
        case 1: l.bump(1); r.bump(1); q = 'A'; n += 4; break;
        case 2: l.bump(1); r.push(0); r.push(0); n += 4; break;
        default: l.push(m - 2); r.push(1); q = 'A'; n += 7;
      }
    }
    if (q == 'A') { back[run]++; if (l.v.size() <= 1) visits++; }
  }
  printf("steps %llu, rules %llu, of them blocks crossed to the right %llu, turns %llu, left list empty %llu\n", n, rules, cross, turns, empty);
  u64 s = 0; int mx = 0;
  for (auto [k, c] : back) { s += c; mx = std::max(mx, k); }
  printf("returns to A %llu, longest way back %d rules; by length:", s, mx);
  for (auto [k, c] : back) if (k <= 12) printf(" %d:%.4f", k, double(c) / s);
  printf("\nblocks: left %zu, right %zu; end of the run: state %c\n", l.v.size(), r.v.size(), q);
}
