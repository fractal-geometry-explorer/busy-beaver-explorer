// The machine as a game on two lists of numbers (lean/Game.lean, `next`; here for segments with at most two marks, which is
// all that came up; the program stops with a message if there are more).
//   g++ -O3 -fopenmp -std=c++17 -o game game.cpp
//   ./game blank A 3000000000          from blank tape in state A (this machine) or B (the twin), so many moves; near misses
//   ./game row TTT.TT.TT.T.TT.TT.TTT.TT.TT      a row of words, T = 101 and . = 00
//   ./game random 400000 20 20000      random rows of at most 20 words 101, each after 0 to 24 zeros; moves for each row
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll INF = 1ll << 60;   // the last segment is 0^INF
struct Seg { ll j; int p; };                                           // 1^p 0^j 101
struct Game {
  vector<ll> L; vector<Seg> R; bool B = true;                          // both lists with the nearest entry last; L.back() >= 1
  ll moves = 0, turns = 0; map<string, ll> *near = nullptr;
  void turn(ll m) { L.pop_back(); if (L.empty()) L.push_back(0); L.back()++; R.push_back({m, 0}); B = true; turns++; }
  static string show(Seg s) { return (s.j >= INF / 2 ? "end" : s.j > 9 ? "4k+" + to_string(s.j % 4) : to_string(s.j)) + string(s.p, '\''); }
  bool move() {                                                        // false: halt
    moves++; Seg s = R.back(); R.pop_back(); ll j = s.j, t = L.back(); auto rest = [&](ll k) { R.push_back({j >= INF / 2 ? INF : j - k, 0}); };
    if (B) { B = false;
      if (s.p) { puts("a mark at the front"); exit(1); }
      if (j == 0) L.back() += 3; else if (j == 1) { L.back()++; L.push_back(2); } else if (j == 2) { L.back()++; L.push_back(0); L.push_back(2); }
      else { rest(3); turn(t); }
      return true; }
    if (near && R.size()) { Seg a = R.back(); if (a.p && j < 7) (*near)[show(s) + " " + show(a)]++;
      if (!j && !s.p && R.size() > 1 && R[R.size() - 2].p) (*near)["0 " + show(a) + " " + show(R[R.size() - 2])]++; }
    if (s.p == 0) {
      if (j == 0) { R.back().p++; turn(t - 1); } else if (j == 1) L.back() += 4; else if (j == 2) { L.back() += 2; L.push_back(2); }
      else if (j == 3) { L.back() += 2; L.push_back(0); L.push_back(2); } else { rest(4); turn(t + 1); } }
    else if (s.p == 1) { if (j == 0) { L.push_back(0); L.push_back(2); } else { rest(1); turn(t - 1); } }
    else if (s.p == 2) { if (j == 0) return false; L.push_back(0); L.push_back(1); rest(1); B = true; }
    else { puts("more than two marks"); exit(1); }
    return true; }
  void row(const vector<ll> &z) { L = {1}; R = {{INF, 0}}; for (int i = (int)z.size() - 1; i >= 0; i--) R.push_back({z[i] + (i == 0), 0}); }
};
int main(int argc, char **v) {
  string m = v[1]; Game g; map<string, ll> near;
  if (m == "blank") { g.near = &near; g.L = {1}; g.R = {{INF, 0}, {v[2][0] == 'A' ? 1 : 0, 0}}; ll N = atoll(v[3]); bool ok = true; while (ok && g.moves < N) ok = g.move();
    printf("%s after %lld moves, %lld turns\n", ok ? "no halt" : "HALT", g.moves, g.turns); for (auto &x : near) printf("  A at %-10s %lld times\n", x.first.c_str(), x.second); }
  else if (m == "row") { vector<ll> z{0}; for (char *q = v[2]; *q; q++) if (*q == 'T') z.push_back(0); else z.back() += 2; z.pop_back();   // 00s after the last 101 are blank
    g.row(z); while (g.move() && g.moves < 1000000000); printf("%lld moves, %lld turns\n", g.moves, g.turns); }
  else { ll runs = atoll(v[2]), N = atoll(v[4]), h = 0; int len = atoi(v[3]);
    #pragma omp parallel for schedule(dynamic, 16)
    for (ll r = 0; r < runs; r++) { mt19937_64 g(r * 7919 + len); int k = g() % len + 1; double p = (1 + g() % 9) / 10.; vector<ll> z;
      for (int i = 0; i < k; i++) { ll y = 0; while ((g() % 1000) < 1000 * p && y < 12) y++; z.push_back(2 * y); }
      Game s; s.row(z); bool ok = true; while (ok && s.moves < N) ok = s.move();
      if (!ok) {
        #pragma omp critical
        { h++; if (h < 5) { for (ll y : z) printf("%s", (string(y / 2, '.') + "T").c_str()); printf(" halts after %lld moves\n", s.moves); } } } }
    printf("%lld of %lld halt\n", h, runs); } }
