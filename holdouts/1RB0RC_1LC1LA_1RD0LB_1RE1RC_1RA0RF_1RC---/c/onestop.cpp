// The one event of lean/OneStop.lean (state C, empty open block, gaps 1 2 1) and the rare block patterns that lead towards it.
//   g++ -O3 -fopenmp -std=c++17 -o /tmp/onestop onestop.cpp
//   /tmp/onestop run 1e10              counts on the real runs from the four starts
//   /tmp/onestop force 1500000 60000 4 10   puts blocks (farthest first) under the head in real return positions, then plays on
#include <bits/stdc++.h>
using namespace std;
struct Game { char m; int o; vector<int> L, G; };  // the last entry of each list is the nearest one
static bool step(Game& c) {                        // false: the game stops
  auto &L = c.L, &G = c.G;
  auto twos = [&](int k) { while (k-- > 0) G.push_back(2); };
  if (c.m == 'R') {
    int b = L.back(), k = b / 3; L.pop_back();
    if (b % 3 == 0) { twos(k - 1); if (L.empty()) L.push_back(4); else L.back() += 4; c.m = 'F'; }
    else if (b % 3 == 1) { twos(k); if (L.empty()) c.m = 'C', c.o = 4; else G.push_back(1); }
    else if (L.empty()) { twos(k); L.push_back(4); c.m = 'F'; }
    else twos(k + 1);
    return true;
  }
  int g = 0;
  if (!G.empty()) { g = G.back(); G.pop_back(); }
  if (c.m == 'F') {
    if (g == 0) L.push_back(5), c.m = 'R';
    else if (g == 1) { if (!G.empty()) { if (G.back() > 2) return false; G.back() += 2; } c.m = 'R'; }
    else if (g == 2) c.m = 'C', c.o = 3;
    else if (g == 3) L.push_back(3);
    else L.push_back(4), c.m = 'C', c.o = 0;
    return true;
  }
  if (g == 0) L.push_back(c.o + 4), c.m = 'R';
  else if (g == 1) c.o += 2;
  else if (g == 2) L.push_back(c.o + 2), c.m = 'F';
  else if (g == 3) L.push_back(c.o + 3), c.o = 0;
  else { L.push_back(c.o + 3); if (!G.empty()) { if (G.back() > 3) return false; G.back()++; } c.m = 'R'; }
  return true;
}
static bool event(const Game& c) {
  size_t n = c.G.size();
  return c.m == 'C' && c.o == 0 && n > 2 && c.G[n - 1] == 1 && c.G[n - 2] == 2 && c.G[n - 3] == 1;
}
static bool pair44(const Game& c) { size_t m = c.L.size(); return m > 1 && c.L[m - 1] == 4 && c.L[m - 2] == 4; }
// at a wall read: the block behind it is about to grow; it stands on a "bare" 4 (a 4 on something other than a 6)
static int growing(const Game& c) {
  size_t m = c.L.size();
  return c.m == 'R' && m > 3 && c.L[m - 1] % 3 == 0 && c.L[m - 3] == 4 && c.L[m - 4] != 6 ? c.L[m - 2] : 0;
}
int main(int argc, char** argv) {
  const vector<Game> start = {{'R', 0, {1}, {}}, {'C', 2, {}, {}}, {'C', 0, {}, {}}, {'R', 0, {2}, {}}};  // A B C E
  if (argc == 3 && string(argv[1]) == "run") {
    long T = atof(argv[2]);
    #pragma omp parallel for
    for (int q = 0; q < 4; q++) {
      Game c = start[q]; long ev = 0, p = 0, g2 = 0, g6 = 0, t = 0; bool ok = true;
      for (; t < T && ok; t++) { ev += event(c); p += pair44(c); int g = growing(c); g2 += g == 2; g6 += g == 6; ok = step(c); }
      #pragma omp critical
      printf("start %c: %ld rules, %s; event %ld, block 4 on 4: %ld, on a bare 4: 2 grows to 6: %ld, 6 grows to 10: %ld\n",
             "ABCE"[q], t, ok ? "no stop" : "STOP", ev, p, g2, g6);
    }
  } else if (argc > 4 && string(argv[1]) == "force") {
    long trials = atol(argv[2]), T = atol(argv[3]), ev = 0, p = 0, stop = 0, used = 0; vector<int> end; vector<Game> pos; mt19937_64 r(11);
    for (int i = 4; i < argc; i++) end.push_back(atoi(argv[i]));
    for (Game s : start) for (long t = 0; t < 20000000; t++) {
      if (t > 1000 && s.m == 'R' && s.L.back() == 5 && s.L.size() > 5 && !s.G.empty() && r() % 200 == 0) pos.push_back(s);
      if (!step(s)) return 1;
    }
    #pragma omp parallel for schedule(dynamic) reduction(+ : ev, p, stop, used)
    for (long i = 0; i < trials; i++) {
      Game c;
      #pragma omp critical
      c = pos[r() % pos.size()];
      if (end.back() == 4 && c.G.back() > 2) continue;  // no block 4 next to a gap 3 or 4: lean's Trip.Neat rules it out
      for (int b : end) c.L.push_back(b);
      used++;
      bool e = false, q = false, s = false;
      for (long t = 0; t < T && !s; t++) { e |= event(c); if (t) q |= pair44(c); s = !step(c); }
      ev += e; p += q; stop += s;
    }
    printf("%ld real positions with the blocks", used); for (int b : end) printf(" %d", b);
    printf(" added: event in %ld, block 4 on 4 in %ld, stop in %ld (%ld rules each)\n", ev, p, stop, T);
  } else return puts("run RULES | force TRIALS RULES BLOCK..."), 1;
}
