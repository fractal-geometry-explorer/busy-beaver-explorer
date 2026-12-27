// Kinds of tape ends, and the search for a small closed set.
//
// 1. Sample right half tapes u ("ends", cut anywhere right of the head) and contexts (left part, state, head cell and a few
//    more cells) from the run. Two ends are of the same kind if every sampled context halts within N steps with one exactly
//    when it does with the other. Putting a cell in front of an end gives an end: the kinds seen in the run are the states
//    of a partial automaton that reads a half tape from the far end.
// 2. For a complete automaton the reachable (left part, state, kind) triples are over-approximated by saturation, with the
//    left parts kept exactly as a finite automaton. No halt reachable from the blank tape would be a proof of non-halting.
//    A depth-first search tries every value for each missing transition that the saturation asks for (the one with the
//    fewest values left first) and drops a choice as soon as a halt is reachable. "none" means the search was exhaustive.
//
//   g++ -O3 -fopenmp -o tailkinds tailkinds.cpp
//   ./tailkinds TABLE contexts ends N maxsteps near extra seconds seed
#include <bits/stdc++.h>
using namespace std;
static int nx[12], wr[12], rt[12];
static const int W = 60000;
struct Ctx { string left, near; int s; };

static bool halts(const Ctx &x, const string &u, long N) {
  static thread_local vector<unsigned char> T(W, 0);
  int p = W / 2, s = x.s, lo = p - (int)x.left.size(), hi = p; bool h = false;
  for (size_t i = 0; i < x.left.size(); i++) T[lo + i] = x.left[i] - '0';
  for (char c : x.near) T[hi++] = c - '0';
  for (char c : u) T[hi++] = c - '0';
  for (long n = 0; n < N; n++) {
    int k = 2 * s + T[p]; if (nx[k] < 0) { h = true; break; }
    T[p] = wr[k]; p += rt[k] ? 1 : -1; s = nx[k]; lo = min(lo, p); hi = max(hi, p); if (p < 5 || p > W - 5) break; }
  fill(T.begin() + lo, T.begin() + hi + 1, 0); return h;
}

typedef vector<array<int, 2>> Dfa;                // d[q][b]: kind after putting cell b in front, -1 = not known
// 1 if a halt is reachable from the blank tape in state A, else 0; `dem` gets the unknown transitions that were asked for
static int saturate(const Dfa &d, set<array<int, 2>> &dem) {
  int n = d.size(), q0 = 6 * n; vector<vector<int>> pre[2];
  for (int b = 0; b < 2; b++) { pre[b].resize(n); for (int i = 0; i < n; i++) if (d[i][b] >= 0) pre[b][d[i][b]].push_back(i); }
  // node 6e+s: head in state s on the first cell of an end of kind e; edge x -c-> y: a left part of x followed by c is one of y
  vector<vector<array<int, 2>>> in(q0 + 1), lm(q0 + 1); vector<vector<int>> eps(q0 + 1); vector<char> seen(q0 + 1, 0);
  set<array<int, 3>> E; set<array<int, 2>> P; deque<array<int, 3>> Q; deque<int> R;
  auto edge = [&](int y, int x, int c) { if (E.insert({y, x, c}).second) { in[y].push_back({x, c}); Q.push_back({y, x, c}); } };
  auto mark = [&](int y) { if (!seen[y]) { seen[y] = 1; R.push_back(y); } };
  auto sub = [&](int x, int y) { if (x == y || !P.insert({x, y}).second) return; eps[x].push_back(y); auto V = in[x]; for (auto &e : V) edge(y, e[0], e[1]); mark(y); };
  edge(q0, q0, 0); sub(q0, 6 * d[0][0]);
  while (R.size() || Q.size()) {
    if (R.size()) { int y = R.front(), s = y % 6, e = y / 6; R.pop_front();
      for (int a = 0; a < 2; a++) for (int r : pre[a][e]) { int k = 2 * s + a; if (nx[k] < 0) return 1;
        if (rt[k]) { edge(6 * r + nx[k], y, wr[k]); mark(6 * r + nx[k]); continue; }
        int f = d[r][wr[k]]; if (f < 0) { dem.insert({r, wr[k]}); continue; }
        lm[y].push_back({f, nx[k]}); auto V = in[y];
        for (auto &x : V) { int z = d[f][x[1]]; if (z < 0) dem.insert({f, x[1]}); else sub(x[0], 6 * z + nx[k]); } } }
    else { auto q = Q.front(); Q.pop_front(); int y = q[0]; auto V = eps[y]; for (int t : V) edge(t, q[1], q[2]);
      for (auto &x : lm[y]) { int z = d[x[0]][q[2]]; if (z < 0) dem.insert({x[0], q[2]}); else sub(q[1], 6 * z + x[1]); } } }
  return 0;
}

int main(int argc, char **v) {
  if (argc < 10) { puts("usage: tailkinds TABLE contexts ends N maxsteps near extra seconds seed"); return 1; }
  for (int i = 0; i < 12; i++) { const char *q = v[1] + 7 * (i / 2) + 3 * (i % 2); wr[i] = q[0] == '1'; rt[i] = q[1] == 'R'; nx[i] = q[2] == '-' ? -1 : q[2] - 'A'; }
  int C = atoi(v[2]), U = atoi(v[3]), near = atoi(v[6]), extra = atoi(v[7]); long N = atol(v[4]); double ml = log(atof(v[5])), limit = atof(v[8]);
  mt19937 g(atoi(v[9])); vector<unsigned char> T; int p, s, lo, hi;
  auto snap = [&]() { long n = (long)exp(ml * (g() % 100000) / 1e5); T.assign(W, 0); p = lo = hi = W / 2; s = 0;
    for (long t = 0; t < n; t++) { int k = 2 * s + T[p]; T[p] = wr[k]; p += rt[k] ? 1 : -1; s = nx[k]; lo = min(lo, p); hi = max(hi, p); } };
  vector<Ctx> cs; for (int i = 0; i < C; i++) { snap(); int j = 1 + g() % near; Ctx x; x.s = s; for (int k = lo; k < p; k++) x.left += '0' + T[k]; for (int k = p; k < p + j; k++) x.near += '0' + T[k]; cs.push_back(x); }
  vector<string> us{""}; map<string, int> ix{{"", 0}};
  for (int tries = 0; (int)us.size() < U && tries < 20 * U; tries++) { snap(); while (hi > p && !T[hi]) hi--; string u;
    for (int k = hi; k >= max(p, hi - 600); k--) { u.insert(u.begin(), '0' + T[k]); if (ix.emplace(u, us.size()).second) us.push_back(u); } }
  auto sig = [&](const string &u) { string x(C, '.'); for (int j = 0; j < C; j++) if (halts(cs[j], u, N)) x[j] = 'H'; return x; };
  vector<string> sg(us.size());
  #pragma omp parallel for schedule(dynamic, 4)
  for (size_t u = 0; u < us.size(); u++) sg[u] = sig(us[u]);
  map<string, int> id; vector<string> name, rep; vector<int> cnt, kind(us.size());
  for (size_t u = 0; u < us.size(); u++) { auto r = id.emplace(sg[u], name.size()); if (r.second) { name.push_back(sg[u]); rep.push_back(us[u]); cnt.push_back(0); }
    int k = kind[u] = r.first->second; cnt[k]++; if (us[u].size() < rep[k].size()) rep[k] = us[u]; }
  int n = name.size(), clash = 0; Dfa d(n + extra, {-1, -1}); d[0][0] = 0;
  for (size_t u = 1; u < us.size(); u++) { auto it = ix.find(us[u].substr(1)); if (it == ix.end()) continue; int &t = d[kind[it->second]][us[u][0] - '0']; if (t < 0) t = kind[u]; else if (t != kind[u]) clash++; }
  printf("%zu ends of %d kinds; %d pairs of ends disagree about a transition\n", us.size(), n, clash);
  for (int i = 0; i < n; i++) printf("  kind %d: %d ends, halts in %ld of %d contexts, then 0 -> %d, 1 -> %d, shortest %s\n", i, cnt[i], (long)count(name[i].begin(), name[i].end(), 'H'), C, d[i][0], d[i][1], rep[i].c_str());
  long calls = 0; int deep = 0; bool out = false; vector<int> used(n + extra, 0); map<array<int, 2>, vector<int>> memo; auto t0 = clock();
  auto order = [&](array<int, 2> x) -> vector<int> & { auto r = memo.emplace(x, vector<int>()); if (!r.second) return r.first->second; vector<array<int, 2>> o;
    string w = x[0] < n ? sig(string(1, '0' + x[1]) + rep[x[0]]) : string(C, '?');
    for (int k = 0; k < n + extra; k++) { int h = k < n ? 0 : C / 8; if (k < n) for (int j = 0; j < C; j++) h += w[j] != name[k][j]; o.push_back({h, k}); }
    sort(o.begin(), o.end()); for (auto &y : o) r.first->second.push_back(y[1]); return r.first->second; };
  function<bool(int)> dfs = [&](int depth) { if (double(clock() - t0) / CLOCKS_PER_SEC > limit) { out = true; return false; }
    set<array<int, 2>> dem; calls++; if (saturate(d, dem)) return false; if (dem.empty()) return true; deep = max(deep, depth);
    array<int, 2> bx{-1, -1}; vector<int> bv; bool first = true; int c = 0;
    for (auto x : dem) { if (++c > 6) break; vector<int> ok; bool fresh = false;
      for (int t : order(x)) { if (t >= n && !used[t]) { if (fresh) continue; fresh = true; } // unused extra kinds are interchangeable
        d[x[0]][x[1]] = t; set<array<int, 2>> dd; calls++; if (!saturate(d, dd)) { ok.push_back(t); if (!first && ok.size() >= bv.size()) break; } }
      d[x[0]][x[1]] = -1; if (first || ok.size() < bv.size()) { bx = x; bv = ok; first = false; } if (bv.size() <= 1) break; }
    for (int t : bv) { d[bx[0]][bx[1]] = t; used[t]++; used[bx[0]]++; if (dfs(depth + 1)) return true; used[t]--; used[bx[0]]--; }
    d[bx[0]][bx[1]] = -1; return false; };
  bool ok = dfs(0);
  printf("closed set with %d+%d kinds: %s (%ld saturations, depth %d, %.0f s)\n", n, extra, ok ? "FOUND" : out ? "none found in the time" : "none", calls, deep, double(clock() - t0) / CLOCKS_PER_SEC);
  if (ok) for (size_t i = 0; i < d.size(); i++) printf("%zu %d %d\n", i, d[i][0], d[i][1]);
}
