// The trip game of lean/Trips.lean (function next) from the four starts. usage: trips START(A,B,C,E) RULES [1: print the lists too]
// Prints the first rule with no successor, if any, the machine steps covered, and the sizes of the lists.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
int main(int argc, char** argv) {
  char st = argv[1][0]; long n = atof(argv[2]), t = 0;
  std::vector<unsigned char> G; std::vector<int> L;          // nearest the head last
  char m = st == 'A' || st == 'E' ? 'R' : 'C';
  long steps = st == 'A' ? 3 : st == 'B' ? 3 : st == 'C' ? 0 : 4;
  int o = st == 'B' ? 2 : 0, b = st == 'E' ? 2 : 1, maxb = 0; // in mode R, b is the whole block (b + 1 in Lean)
  for (; t < n; t++) {
    if (m == 'R') {
      int c = b - 1, k = c / 3, r = c % 3; steps += 5L * k;
      if (r == 0) { for (int i = 0; i < k; i++) G.push_back(2);
        if (L.empty()) { m = 'C'; o = 4; steps += 5; }
        else { G.push_back(1); b = L.back(); L.pop_back(); steps += 2; } }
      else if (r == 1) { for (int i = 0; i < k; i++) G.push_back(2);
        if (L.empty()) { L.push_back(4); m = 'F'; steps += 11; }
        else { G.push_back(2); b = L.back(); L.pop_back(); steps += 7; } }
      else { for (int i = 0; i < k; i++) G.push_back(2);
        if (L.empty()) L.push_back(4); else L.back() += 4;
        maxb = std::max(maxb, L.back()); m = 'F'; steps += 9; }
      continue;
    }
    int g = 0; if (!G.empty()) { g = G.back(); G.pop_back(); }
    if (m == 'F') {
      if (g == 1) { if (L.empty()) break; if (!G.empty()) { if (G.back() > 2) break; G.back() += 2; }
        b = L.back(); L.pop_back(); m = 'R'; steps += 9; }
      else if (g == 2) { m = 'C'; o = 3; steps += 3; }
      else if (g == 3) { L.push_back(3); steps += 4; }
      else if (g == 4) { L.push_back(4); m = 'C'; o = 0; steps += 5; }
      else { b = 5; m = 'R'; steps += 7; }
    } else {
      if (g == 1) { o += 2; steps += 2; }
      else if (g == 2) { L.push_back(o + 2); m = 'F'; steps += 3; }
      else if (g == 3) { L.push_back(o + 3); o = 0; steps += 4; }
      else if (g == 4) { if (!G.empty()) { if (G.back() > 3) break; G.back()++; } b = o + 3; m = 'R'; steps += 9; }
      else { b = o + 4; m = 'R'; steps += 6; }
    }
  }
  printf("start %c: %s after %ld trip rules, %ld machine steps; %zu blocks (largest wall sum %d), %zu gaps\n",
         st, t < n ? "NO SUCCESSOR" : "no stop", t, steps, L.size(), maxb, G.size());
  if (argc > 3) { printf("%c %d L", m, m == 'C' ? o : m == 'R' ? b : 0); for (int x : L) printf(" %d", x); printf(" G"); for (int x : G) printf(" %d", x); puts(""); }
}
