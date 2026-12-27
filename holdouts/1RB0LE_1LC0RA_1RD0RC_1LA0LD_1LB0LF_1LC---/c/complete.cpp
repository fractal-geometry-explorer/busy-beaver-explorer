// Can a description of the tape learnt from the run be completed at all?  Our code, trusted, not a proof in Lean.
//
// A description gives every tape text on each side of the head (read towards the head, from the blank end) one of finitely
// many states, so that the state after one more cell depends only on the state before and on that cell.  It proves that the
// machine never halts if no halt is reachable when a cell taken off a side may be any cell that was put on in that state.
// Here two texts get the same state when their last M runs agree.  A text is read as gaps (the number of 0s after each 1),
// equal gaps in a row are a run, and its length counts up to 1 and modulo 3 beyond.  The program runs the machine for STEPS
// steps and collects the transitions between states that really occur.  These are forced.  Every other transition that is
// needed leads to a new state of its own, which is the most careful choice.  "HALT" means that a halt is reachable even so:
// then NO description that treats these texts alike can work, whatever it does elsewhere.
// Optional: MOD and PAR=1 let the states also know the length modulo MOD, and the parity of the 1s at even and at odd places.
//
// 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- from START 0; its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- from 4.
// g++ -O2 -std=c++17 -o complete complete.cpp && ./complete START M STEPS CAP [MOD PAR SEED]    e.g. ./complete 0 2 3e8 4e7
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static const int T[6][2][3] = {{{1,1,1},{0,0,4}}, {{1,0,2},{0,1,0}}, {{1,1,3},{0,1,2}},   // write, right?, state
                               {{1,0,0},{0,0,3}}, {{1,0,1},{0,0,5}}, {{1,0,2},{-1,0,0}}};
static int M, MOD = 1, PAR = 0;

struct Classes {                                  // names: "0" blank, else 3 tag bytes, runs (gap, length), open gap
  unordered_map<string, int> id; vector<string> name; vector<array<int, 2>> memo;
  int get(const string& s) {
    auto it = id.emplace(s, (int)name.size());
    if (it.second) name.push_back(s), memo.push_back({-1, -1});
    return it.first->second;
  }
  int next(int x, int b) {
    if (memo[x][b] >= 0) return memo[x][b];
    string s = name[x]; int r;
    if (s == "0") {
      string t = "000a"; t[0] = '0' + 1 % MOD; if (PAR) t[1] = '1';
      r = b ? get(t) : x;
    } else {
      string tag = s.substr(0, 3); s = s.substr(3); int len = tag[0] - '0';
      if (b && PAR) tag[1 + (len & 1)] ^= 1;
      tag[0] = '0' + (len + 1) % MOD;
      char gap = s.back();
      if (!b) { if (gap < 'g') s.back() = gap + 1; }
      else {
        s.pop_back(); int n = s.size();
        if (n >= 2 && s[n - 2] == gap) { int k = s[n - 1] - '0' + 1; s[n - 1] = '0' + (k > 4 ? 2 : k); }
        else { s += gap; s += '1'; if ((int)s.size() > 2 * M) s = s.substr(s.size() - 2 * M); }
        s += 'a';
      }
      r = get(tag + s);
    }
    return memo[x][b] = r;
  }
} cls[2];

typedef pair<int, int> P;
static vector<array<int, 2>> to[2];               // transitions of the description
static vector<vector<P>> from[2], waiting[2];     // (state, cell) that lead here; (other side, machine state) that took a cell here
static unordered_set<u64> seen; static deque<u64> todo;

static void add(int s, int h, int l, int r) {
  u64 k = (((u64)l << 30 | r) << 4) | (s << 1 | h);
  if (seen.insert(k).second) todo.push_back(k);
}
static void put(int side, int x, int other, int s, int h) { side ? add(s, h, other, x) : add(s, h, x, other); }
static int fresh(int f) { to[f].push_back({-1, -1}); from[f].push_back({}); waiting[f].push_back({}); return to[f].size() - 1; }

int main(int c, char** v) {
  if (c < 5) return puts("usage: complete START M STEPS CAP [MOD PAR SEED]"), 1;
  int start = atoi(v[1]); M = atoi(v[2]); double steps = atof(v[3]); size_t cap = atof(v[4]);
  if (c > 6) MOD = atoi(v[5]), PAR = atoi(v[6]);
  mt19937 rng(c > 7 ? atoi(v[7]) : 1);
  set<array<int, 3>> real[2]; cls[0].get("0"); cls[1].get("0");
  { const int Z = 1 << 22; vector<char> t(2 * Z, 0); vector<int> l(2 * Z, 0), r(2 * Z, 0); int h = Z, s = start;
    for (long n = 0; n < (long)steps; n++) {
      const int* x = T[s][(int)t[h]]; t[h] = x[0];
      if (x[1]) { int q = l[h]; l[h + 1] = cls[0].next(q, x[0]); real[0].insert({q, x[0], l[h + 1]}); h++; }
      else { int q = r[h]; r[h - 1] = cls[1].next(q, x[0]); real[1].insert({q, x[0], r[h - 1]}); h--; }
      s = x[2];
    } }
  size_t base[2];
  for (int f = 0; f < 2; f++) {
    while (to[f].size() < cls[f].name.size()) fresh(f);
    real[f].insert({0, 0, 0}); base[f] = to[f].size();
    for (auto& e : real[f]) to[f][e[0]][e[1]] = e[2], from[f][e[2]].push_back({e[0], e[1]});
  }
  add(start, 0, 0, 0); bool halt = false;
  while (!todo.empty() && seen.size() < cap) {
    u64 k; if (rng() % 100 < 85) k = todo.back(), todo.pop_back(); else k = todo.front(), todo.pop_front();
    int h = k & 1, s = k >> 1 & 7, x[2] = {(int)(k >> 34), (int)(k >> 4 & ((1 << 30) - 1))};
    const int* t = T[s][h]; if (t[0] < 0) { halt = true; break; }
    int f = t[1] ? 0 : 1, g = 1 - f, n = to[f][x[f]][t[0]];
    if (n < 0) {
      n = fresh(f); to[f][x[f]][t[0]] = n; from[f][n].push_back({x[f], t[0]});
    }
    waiting[g][x[g]].push_back({n, t[2]});
    for (size_t i = 0; i < from[g][x[g]].size(); i++) { P e = from[g][x[g]][i]; put(g, e.first, n, t[2], e.second); }
  }
  printf("start %d, last %d runs, tags %d %d, %g steps: %zu and %zu states, %zu new, %zu configurations: %s\n", start, M, MOD, PAR,
         steps, base[0], base[1], to[0].size() + to[1].size() - base[0] - base[1], seen.size(),
         halt ? "HALT, cannot be completed" : todo.empty() ? "CLOSED, never halts" : "undecided at the cap");
}
