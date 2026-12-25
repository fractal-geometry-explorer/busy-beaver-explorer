// The trip game (lean/Trips.lean) on run-length coded lists, about 3.5 times faster than c/onestop.cpp.
//   g++ -O3 -march=native -fopenmp -std=c++17 -o /tmp/chain chain.cpp
//   /tmp/chain check                     same lists as the rule-by-rule game, 3e7 rules from each start
//   /tmp/chain run 1e12                  from the four starts; about 20 minutes on 4 cores
//   /tmp/chain random 20000000 5000 60 21   random starting gap lists: tapes, rules, longest list in words, seed
//   /tmp/chain firsts 1e10               first growths from the four starts, and whether the gaps ahead are fair (lean/Growth.lean)
//   /tmp/chain aged 500000 100000 20 1   the same in short games from random fair lists, by age: games, rules, words, seed
//   /tmp/chain list 100000 4 5 5 / 4 1 2 2  one position: state F, blocks farthest first, gaps nearest first
//   /tmp/chain force 200000 60000 4 4 5 6   real positions with blocks put under the head
// Counted: a block 2 on a bare 4 (a 4 on something other than a 6 or the end) growing to 6, a larger block there growing
// (6 to 10), a block 4 directly on a block 4 that is not the farthest one, the event of lean/OneStop.lean, the gate of lean/Gate.lean, a stop.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct Run { int v; ll n; };
static void push(vector<Run>& s, int v, ll n = 1) {
  if (n <= 0) return;
  if (!s.empty() && s.back().v == v) s.back().n += n; else s.push_back({v, n});
}
static int pop(vector<Run>& s) { int v = s.back().v; if (--s.back().n == 0) s.pop_back(); return v; }
struct Game {
  char m = 'F'; int o = 0; vector<Run> L, G; ll t = 0;  // the last entry is the nearest; t counts rules
  int block(int i) const { for (size_t k = L.size(); k-- > 0;) { if (i < L[k].n) return L[k].v; i -= L[k].n; } return 0; }
  bool step() {  // one rule, or a whole run of equal ones; false: the game stops
    if (m == 'R') {
      Run b = L.back();
      if (b.v % 3 == 2 && (b.n > 1 || L.size() > 1)) {
        ll c = L.size() > 1 ? b.n : b.n - 1;
        push(G, 2, c * (b.v / 3 + 1)); t += c;
        if (c == b.n) L.pop_back(); else L.back().n = 1;
        return true;
      }
      int v = pop(L), k = v / 3; bool end = L.empty(); t++;
      if (v % 3 == 0) { push(G, 2, k - 1); int c = end ? 0 : pop(L); push(L, c + 4); m = 'F'; }
      else if (v % 3 == 1) { push(G, 2, k); if (end) m = 'C', o = 4; else push(G, 1); }
      else push(G, 2, k), push(L, 4), m = 'F';
      return true;
    }
    if (G.empty()) { t++; push(L, m == 'F' ? 5 : o + 4); m = 'R'; return true; }
    if (m == 'F' && G.back().v == 2) {
      ll n = G.back().n; G.pop_back(); push(L, 5, n / 2); t += n;
      if (n & 1) m = 'C', o = 3;
      return true;
    }
    int g = pop(G); t++;
    if (m == 'F') {
      if (g == 1) { if (!G.empty()) { int h = pop(G); if (h > 2) return false; push(G, h + 2); } m = 'R'; }
      else if (g == 3) push(L, 3);
      else push(L, 4), m = 'C', o = 0;
    } else if (g == 1) o += 2;
    else if (g == 2) push(L, o + 2), m = 'F';
    else if (g == 3) push(L, o + 3), o = 0;
    else { push(L, o + 3); if (!G.empty()) { int h = pop(G); if (h > 3) return false; push(G, h + 1); } m = 'R'; }
    return true;
  }
};
struct Count {
  ll grow2 = 0, grow6 = 0, pair44 = 0, event = 0, gate = 0, stop = 0;
  void look(const Game& g) {
    size_t z = g.G.size();
    if (g.m == 'R' && g.L.back().v % 3 == 0 && g.block(2) == 4 && g.block(3) && g.block(3) != 6)
      (g.block(1) == 2 ? grow2 : grow6) += g.block(1) != 4;
    pair44 += g.block(0) == 4 && g.block(1) == 4 && g.block(2);
    gate += g.m == 'R' && g.L.back().v == 4 && z > 2 && g.G[z - 1].v == 1 && g.G[z - 2].v == 2 && g.G[z - 2].n == 1 && g.G[z - 3].v == 1;
    event += g.m == 'C' && !g.o && z > 2 && g.G[z - 1].v == 1 && g.G[z - 2].v == 2 && g.G[z - 2].n == 1 && g.G[z - 3].v == 1;
  }
};
static Game start(int q) {  // A B C E
  Game g;
  if (q == 0 || q == 3) g.m = 'R', g.L = {{q ? 2 : 1, 1}}; else g.m = 'C', g.o = q == 1 ? 2 : 0;
  return g;
}
static bool fair(const Game& g, ll add) {  // words 2 2, 4 2 and 1 2 2 only, with `add` gaps 2 put in front
  int mark = 0; ll r = add;
  auto bad = [&] { return mark == 4 ? r % 2 == 0 : r % 2 != 0; };
  for (size_t k = g.G.size(); k-- > 0;) {
    if (g.G[k].v == 2) { r += g.G[k].n; continue; }
    for (ll j = 0; j < g.G[k].n; j++) { if (bad()) return false; mark = g.G[k].v; r = 0; }
  }
  return !bad();
}
struct Firsts {  // by age of the game, powers of ten
  ll first[20] = {}, unfair[20] = {}, second[20] = {};
  void look(const Game& g) {
    if (g.m != 'R' || g.L.back().v % 3 || g.block(2) != 4 || !g.block(3) || g.block(3) == 6) return;
    int d = log10(g.t + 1.0);
    if (g.block(1) == 2) first[d]++, unfair[d] += !fair(g, g.L.back().v / 3 - 1); else if (g.block(1) == 6) second[d]++;
  }
  void add(const Firsts& o) { for (int d = 0; d < 20; d++) first[d] += o.first[d], unfair[d] += o.unfair[d], second[d] += o.second[d]; }
  void print() const {
    for (int d = 0; d < 20; d++) if (first[d] || second[d])
      printf("  rules 1e%d to 1e%d: first growths %lld, gaps ahead not fair %lld, second growths %lld\n", d, d + 1, first[d], unfair[d], second[d]);
  }
};
static vector<int> flat(const vector<Run>& s) { vector<int> r; for (auto& x : s) r.insert(r.end(), x.n, x.v); return r; }
int main(int argc, char** argv) {
  string cmd = argc > 1 ? argv[1] : "";
  if (cmd == "check") {
    for (int q = 0; q < 4; q++) {  // the slow game cuts every run into single entries
      Game f = start(q), s = f; ll n = 0;
      while (f.t < 30000000) {
        f.step();
        while (s.t < f.t) {
          if (s.m == 'F' && !s.G.empty() && s.G.back().v == 2) { pop(s.G); s.m = 'C'; s.o = 3; s.t++; }
          else if (s.m == 'R' && s.L.back().v % 3 == 2 && (s.L.size() > 1 || s.L.back().n > 1)) {
            int v = pop(s.L); push(s.G, 2, v / 3 + 1); s.t++;
          } else s.step();
        }
        if (f.t % 4999 == 0 || f.t < 20000) { n++; if (flat(f.L) != flat(s.L) || flat(f.G) != flat(s.G) || f.m != s.m) return puts("DIFFERENT"), 1; }
      }
      printf("start %c: %lld places agree\n", "ABCE"[q], n);
    }
  } else if (cmd == "run" && argc == 3) {
    ll T = atof(argv[2]);
    #pragma omp parallel for
    for (int q = 0; q < 4; q++) {
      Game g = start(q); Count c;
      while (g.t < T && !c.stop) { c.look(g); c.stop = !g.step(); }
      #pragma omp critical
      printf("start %c: %.4g rules, 2 to 6: %lld, 6 to 10: %lld, 4 on 4: %lld, event: %lld, gate: %lld, stop: %lld\n",
             "ABCE"[q], (double)g.t, c.grow2, c.grow6, c.pair44, c.event, c.gate, c.stop);
    }
  } else if (cmd == "random" && argc == 6) {
    // words S = 1, P = 2 2, Q = 4 2 (nearest gap first), a P behind every S, no S nearest to the head: then lean's Trip.Neat holds
    ll N = atoll(argv[2]), T = atof(argv[3]), sg2 = 0, sg6 = 0, t6 = 0, t44 = 0, tev = 0, tga = 0, tst = 0; int len = atoi(argv[4]), seed = atoi(argv[5]);
    #pragma omp parallel for schedule(dynamic) reduction(+ : sg2, sg6, t6, t44, tev, tga, tst)
    for (ll i = 0; i < N; i++) {
      mt19937_64 r(seed * 1000003ull + i); int n = r() % len + 1, w = r() % 4 + 1; char last = 0; Game g; g.L = {{4, 1}};
      for (int k = 0; k <= n; k++) {
        int c = r() % (w + 2);
        if (k == n) { if (last != 'S') break; c = 2; }
        if (c == 0 && last == 'P') push(g.G, 1), last = 'S';
        else if (c == 1) push(g.G, 2), push(g.G, 4), last = 'Q';
        else push(g.G, 2, 2), last = 'P';
      }
      Count c; while (g.t < T && !c.stop) { c.look(g); c.stop = !g.step(); }
      sg2 += c.grow2; sg6 += c.grow6; t6 += c.grow6 > 0; t44 += c.pair44 > 0; tev += c.event > 0; tga += c.gate > 0; tst += c.stop;
    }
    printf("%lld tapes, %lld rules each: 2 to 6: %lld times; 6 to 10: %lld times, on %lld tapes; tapes with 4 on 4: %lld, event: %lld, gate: %lld, stop: %lld\n",
           N, T, sg2, sg6, t6, t44, tev, tga, tst);
  } else if (cmd == "force" && argc > 4) {
    // blocks (farthest first) put under the head in real return positions; those that lean's Trip.Neat excludes are skipped
    ll N = atoll(argv[2]), T = atof(argv[3]), used = 0, tga = 0, tst = 0, alone = 0; vector<int> end; vector<Game> pos; mt19937_64 r(5);
    for (int i = 4; i < argc; i++) end.push_back(atoi(argv[i]));
    for (int q = 0; q < 4; q++) for (Game g = start(q); g.t < 300000000; g.step())
      if (g.t > 1000 && r() % 300 == 0 && g.m == 'R' && g.L.back().v == 5 && !g.G.empty()) pos.push_back(g);
    #pragma omp parallel for schedule(dynamic) reduction(+ : used, tga, tst, alone)
    for (ll i = 0; i < N; i++) {
      mt19937_64 q(i * 77 + 1); Game g = pos[q() % pos.size()];
      if (end.back() == 4 && g.G.back().v > 2) continue;
      for (int b : end) push(g.L, b);
      Count c; ll last = g.t + T;
      while (g.t < last && !c.stop) { c.look(g); c.stop = !g.step(); }
      used++; tga += c.gate > 0; tst += c.stop; alone += c.stop && !c.gate;
    }
    printf("%lld positions with the blocks", used); for (int b : end) printf(" %d", b);
    printf(" added: gate in %lld, stop in %lld, stop without the gate in %lld (%lld rules each)\n", tga, tst, alone, T);
  } else if (cmd == "firsts" && argc == 3) {
    ll T = atof(argv[2]);
    #pragma omp parallel for
    for (int q = 0; q < 4; q++) {
      Game g = start(q); Firsts f; bool go = true;
      while (go && g.t < T) { f.look(g); go = g.step(); }
      #pragma omp critical
      { printf("start %c%s\n", "ABCE"[q], go ? "" : ": STOP"); f.print(); }
    }
  } else if (cmd == "aged" && argc == 6) {
    ll N = atoll(argv[2]), T = atof(argv[3]), stops = 0; int len = atoi(argv[4]), seed = atoi(argv[5]); Firsts all;
    #pragma omp parallel
    {
      Firsts f;
      #pragma omp for schedule(dynamic, 100) reduction(+ : stops)
      for (ll i = 0; i < N; i++) {
        mt19937_64 r(seed * 1000003ull + i); Game g; g.L = {{4, 1}};
        for (int n = r() % len + 1; n > 0; n--) {
          int c = r() % 3;
          if (c == 0) push(g.G, 2, 2), push(g.G, 1); else if (c == 1) push(g.G, 2), push(g.G, 4); else push(g.G, 2, 2);
        }
        bool go = true; while (go && g.t < T) { f.look(g); go = g.step(); }
        stops += !go;
      }
      #pragma omp critical
      all.add(f);
    }
    printf("%lld games, %lld stop\n", N, stops); all.print();
  } else if (cmd == "list" && argc > 4) {
    ll T = atof(argv[2]); Game g; vector<int> gaps; int i = 3;
    for (; i < argc && string(argv[i]) != "/"; i++) push(g.L, atoi(argv[i]));
    for (i++; i < argc; i++) gaps.push_back(atoi(argv[i]));
    for (size_t k = gaps.size(); k-- > 0;) push(g.G, gaps[k]);
    Count c, d;
    while (g.t < T && !c.stop) {
      d = c; c.look(g);
      if (c.pair44 > d.pair44 && !d.pair44) printf("rule %lld: 4 on 4\n", g.t);
      if (c.gate > d.gate) printf("rule %lld: gate\n", g.t);
      c.stop = !g.step();
    }
    printf(c.stop ? "stop at rule %lld\n" : "no stop in %lld rules\n", g.t);
  } else return puts("check | run RULES | random TAPES RULES WORDS SEED | force TRIALS RULES BLOCK... | firsts RULES | aged GAMES RULES WORDS SEED | list RULES BLOCK... / GAP..."), 1;
}
