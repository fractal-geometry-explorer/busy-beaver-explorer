// dfa_ctl: closed-set search with explicit side automata.
//
// usage: dfa_ctl MACHINE K LEFT.dfa RIGHT.dfa T [MAXCFG] [OUT.cert]
//
// An abstract configuration is (state, exact window of 2K+1 cells with the head in the middle, sL, sR). sL is the
// state of the LEFT automaton after reading the cells left of the window from the far left towards the head (the
// blank tape first); sR the state of the RIGHT automaton after reading the cells right of the window from the far
// right towards the head. Every state that is not dead accepts (the languages are prefix closed).
//
// The search starts from the real configuration after T steps from blank tape (the first T steps are simulated and
// must not halt; both sides must be accepted). A head move pushes the outer window cell into one automaton
// (deterministic; a dead state is a VIOLATION: the language is not closed) and pops the nearest cell of the other
// automaton (all predecessors (s', c) with delta(s', c) = s among states reachable from the start).
//
// If no reachable abstract configuration halts and no push dies, every configuration of the real run from step T on
// is covered by the set (induction on steps), so the machine never halts: it prints CLOSED and "result NONHALT", and
// with OUT.cert writes the set (one configuration per line: state, window bits, sL, sR) for an independent check.
//
// DFA file format: first line "N START", then N lines "next0 next1" (-1 = dead).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <deque>
#include <cstdint>
#include <string>
#include <set>
static bool MISSMODE=false; static std::set<std::pair<int,std::pair<int,int>>> MISS;
using namespace std;

static int NS[6][2], WR[6][2], MV[6][2];

struct DFA {
  int n, start; vector<int> d[2]; vector<vector<pair<int, int>>> pre; vector<char> reach;
  bool load(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) return false;
    if (fscanf(f, "%d %d", &n, &start) != 2) return false;
    d[0].resize(n); d[1].resize(n);
    for (int i = 0; i < n; i++) if (fscanf(f, "%d %d", &d[0][i], &d[1][i]) != 2) return false;
    fclose(f);
    reach.assign(n, 0); reach[start] = 1; vector<int> st{start};
    while (!st.empty()) { int s = st.back(); st.pop_back(); for (int c = 0; c < 2; c++) { int t = d[c][s]; if (t >= 0 && !reach[t]) { reach[t] = 1; st.push_back(t); } } }
    pre.assign(n, {});
    for (int s = 0; s < n; s++) if (reach[s]) for (int c = 0; c < 2; c++) if (d[c][s] >= 0) pre[d[c][s]].push_back({s, c});
    return true;
  }
};

struct Cfg { uint8_t q; uint64_t win; int32_t sl, sr; };
struct Key { uint64_t a, b; bool operator==(const Key &o) const { return a == o.a && b == o.b; } };
struct KH { size_t operator()(const Key &k) const { return k.a * 0x9E3779B97F4A7C15ULL ^ (k.b * 0xC2B2AE3D27D4EB4FULL + (k.b >> 29)); } };
static Key key(const Cfg &c) { return Key{c.win, ((uint64_t)c.q << 56) | ((uint64_t)(uint32_t)c.sl << 28) | (uint32_t)c.sr}; }
static Cfg unkey(const Key &k) { return Cfg{(uint8_t)(k.b >> 56), k.a, (int32_t)((k.b >> 28) & 0xfffffff), (int32_t)(k.b & 0xfffffff)}; }

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: dfa_ctl MACHINE K LEFT.dfa RIGHT.dfa T [MAXCFG] [OUT.cert]\n"); return 9; }
  const char *s = argv[1];
  for (int q = 0; q < 6; q++) for (int y = 0; y < 2; y++) {
    const char *p = s + q * 7 + y * 3;
    if (p[2] == '-') { NS[q][y] = -1; continue; }
    WR[q][y] = p[0] - '0'; MV[q][y] = p[1] == 'R' ? 1 : -1; NS[q][y] = p[2] - 'A';
  }
  int K = atoi(argv[2]); int W = 2 * K + 1; if (W > 63) { fprintf(stderr, "K too big\n"); return 9; }
  DFA L, R; if (!L.load(argv[3]) || !R.load(argv[4])) { fprintf(stderr, "cannot read DFA\n"); return 9; }
  long long T = atoll(argv[5]); long long maxcfg = argc > 6 ? atoll(argv[6]) : 200000000; const char *out = argc > 7 ? argv[7] : nullptr;
  Cfg c0;
  {
    int SZ = 1 << 23; vector<uint8_t> t(SZ, 0); long long h = SZ / 2, lo = h, hi = h; int q = 0;
    for (long long i = 0; i < T; i++) { int y = t[h]; int ns = NS[q][y]; if (ns < 0) { printf("halts at step %lld\n", i); return 1; } t[h] = WR[q][y]; h += MV[q][y]; q = ns; if (h < lo) lo = h; if (h > hi) hi = h; }
    int sl = L.start; for (long long x = lo - 2; x < h - K; x++) { sl = L.d[t[x]][sl]; if (sl < 0) { printf("seed: left side (%lld cells) not in the language at cell %lld\n", h - K - lo, x - lo); return 2; } }
    int sr = R.start; for (long long x = hi + 2; x > h + K; x--) { sr = R.d[t[x]][sr]; if (sr < 0) { printf("seed: right side not in the language at cell %lld from the right end\n", hi - x); return 2; } }
    uint64_t w = 0; for (int j = 0; j < W; j++) w |= (uint64_t)t[h - K + j] << j;
    c0 = Cfg{(uint8_t)q, w, sl, sr};
    printf("seeded at step %lld (width %lld); DFA states: left %d, right %d\n", T, hi - lo + 1, L.n, R.n);
  }
  MISSMODE = getenv("MISSMODE") != nullptr;
  unordered_map<Key, Key, KH> par; const Key NONE{~0ULL, ~0ULL};
  deque<Cfg> Q; par[key(c0)] = NONE; Q.push_back(c0);
  auto report = [&](const Cfg &c, const char *what) {
    printf("%s\n", what);
    vector<Key> path; Key k = key(c);
    while (!(k == NONE) && path.size() < 50) { path.push_back(k); k = par[k]; }
    for (int i = (int)path.size() - 1; i >= 0; i--) {
      Cfg x = unkey(path[i]); printf("  %c sL=%d [", 'A' + x.q, x.sl);
      for (int j = 0; j < W; j++) { if (j == K) putchar('<'); putchar('0' + ((x.win >> j) & 1)); if (j == K) putchar('>'); }
      printf("] sR=%d\n", x.sr);
    }
    printf("configs %zu\n", par.size());
    if (const char *po = getenv("PATHOUT")) {  // the whole path, oldest first: q win sL sR
      FILE *f = fopen(po, "w"); vector<Key> all; Key k2 = key(c);
      while (!(k2 == NONE)) { all.push_back(k2); k2 = par[k2]; }
      for (int i = (int)all.size() - 1; i >= 0; i--) { Cfg x = unkey(all[i]); fprintf(f, "%d %llu %d %d\n", x.q, (unsigned long long)x.win, x.sl, x.sr); }
      fclose(f);
    }
  };
  while (!Q.empty()) {
    Cfg c = Q.front(); Q.pop_front();
    if ((long long)par.size() > maxcfg) { printf("LIMIT %zu configurations\n", par.size()); return 3; }
    int y = (c.win >> K) & 1; int ns = NS[c.q][y];
    if (ns < 0) { report(c, "HALT reachable in the abstraction"); return 1; }
    uint64_t w = (c.win & ~(1ULL << K)) | ((uint64_t)WR[c.q][y] << K);
    static vector<Cfg> nx; nx.clear();
    if (MV[c.q][y] > 0) {
      int a = L.d[w & 1][c.sl]; if (a < 0) { if (MISSMODE) { MISS.insert({0,{c.sl,(int)(w&1)}}); continue; } report(c, "VIOLATION: left side leaves its language"); return 2; }
      for (auto [st, cc] : R.pre[c.sr]) if (R.reach[st]) nx.push_back(Cfg{(uint8_t)ns, (w >> 1) | ((uint64_t)cc << (W - 1)), a, st});
    } else {
      int a = R.d[(w >> (W - 1)) & 1][c.sr]; if (a < 0) { if (MISSMODE) { MISS.insert({1,{c.sr,(int)((w>>(W-1))&1)}}); continue; } report(c, "VIOLATION: right side leaves its language"); return 2; }
      for (auto [st, cc] : L.pre[c.sl]) if (L.reach[st]) nx.push_back(Cfg{(uint8_t)ns, ((w << 1) & ((1ULL << W) - 1)) | (uint64_t)cc, st, a});
    }
    for (auto &n2 : nx) { Key k = key(n2); if (!par.count(k)) { par[k] = key(c); Q.push_back(n2); } }
  }
  if (!MISS.empty()) { for (auto &m : MISS) printf("MISS %d %d %d\n", m.first, m.second.first, m.second.second); printf("MISSING %zu\n", MISS.size()); return 5; }
  printf("CLOSED: %zu configurations, no halt, no violation\n", par.size());
  if (out) {
    FILE *f = fopen(out, "w");
    fprintf(f, "%s %d %zu\n", argv[1], K, par.size());
    for (auto &kv : par) { Cfg c = unkey(kv.first); fprintf(f, "%d %llu %d %d\n", c.q, (unsigned long long)c.win, c.sl, c.sr); }
    fclose(f);
    printf("certificate written to %s\n", out);
  }
  printf("result NONHALT\n");
  return 0;
}
