// tokfar: search for busycoq FAR certificates whose DFA reads the abstracted side of the tape as a word of TOKENS.
//
// The cell-level DFA handed to the FAR closure (farclosure.h) is the product of a fixed tokenizer (a sequential
// transducer on cells, read from the blank far end toward the head) and a small token DFA, which is searched for.
// Every certificate found is still an ordinary cell-level DFA, so busycoq's checker accepts it unchanged
// (far_table_coq.py); the tokens only change which DFAs the search tries first.
//
// Tokenizers (reading order = from the far end toward the head; K = run-length cap):
//   cells     token = the cell itself                                         (baseline, plain FAR)
//   zr K      a 1 closes a token "0^c 1", c = zeros since the last 1, capped at K (K means >= K)
//   or K      a 0 closes a token "1^c 0", c = ones since the last 0, capped at K
//   rle K     a change of symbol closes a token (symbol, run length capped at K)
// The tokenizer state (pending run) is part of the cell DFA state, so its blank far end is a fixed point.
//
// usage: tokfar MACHINE MIRROR SCHEME K NMAX MAXEVENTS MAXNODES [out.dfa]
// exit: prints CLOSED / NOTFOUND / LIMIT and, if CLOSED, writes the reachable cell DFA as a .dfa table.
#include "farclosure.h"
using namespace std;
typedef long long ll;

struct Tok {  // sequential transducer: state c, read bit -> (new c, emitted token or -1)
  int kind, K, P, A, cinit;
  void init(const string& s, int k) {
    K = k;
    if (s == "cells") { kind = 0; P = 1; A = 2; cinit = 0; }
    else if (s == "zr") { kind = 1; P = K + 1; A = K + 1; cinit = K; }
    else if (s == "or") { kind = 2; P = K + 1; A = K + 1; cinit = 0; }
    else if (s == "rle") { kind = 3; P = 2 * K; A = 2 * K; cinit = K - 1; }  // c = bit*K + (len-1)
    else { fprintf(stderr, "bad scheme\n"); exit(2); }
  }
  pair<int,int> step(int c, int b) const {
    switch (kind) {
      case 0: return {0, b};
      case 1: if (b == 0) return {min(c + 1, K), -1}; return {0, c};
      case 2: if (b == 1) return {min(c + 1, K), -1}; return {0, c};
      default: { int bit = c / K, len = c % K; if (b == bit) return {bit * K + min(len + 1, K - 1), -1};
        return {b * K, c}; }  // emit token (bit, len capped), start new run of b with length 1
    }
  }
};

struct NeedEx { int q, t; };
static Tok T; static int NMAX; static vector<int> dt; // dt[q*A+t], -1 undefined
static ll nodes = 0, maxNodes, maxEvents; static FarTM gtm;
static int WIN = 0, MODM = 1; static ll WMOD = 1;  // window mode: token DFA state = (last WIN tokens, count mod MODM)
static inline int winStep(int q, int tok) {
  ll w = q / MODM; int m = q % MODM;
  bool blankTok = (T.kind == 0 || T.kind == 2);           // these tokenizers emit token 0 on the blank far end
  int code = blankTok ? tok : tok + 1;                      // others pad with an extra symbol 0
  int base = T.A + (blankTok ? 0 : 1);
  ll w2 = (w * base + code) % WMOD;
  int m2 = (blankTok && tok == 0) ? m : (m + 1) % MODM;
  return (int)(w2 * MODM + m2);
}

static inline int cid(int q, int c) { return q * T.P + ((c - T.cinit + T.P) % T.P); }
static inline void dec(int id, int& q, int& c) { q = id / T.P; c = (id % T.P + T.cinit) % T.P; }

static ll deltaCell(ll r, ll b) {
  int q, c; dec((int)r, q, c);
  auto [c2, tok] = T.step(c, (int)b);
  int q2 = q;
  if (tok >= 0 && WIN > 0) q2 = winStep(q, tok);
  else if (tok >= 0) { int v = dt[q * T.A + tok]; if (v < 0) throw NeedEx{q, tok}; q2 = v; }
  return cid(q2, c2);
}

static int used() { int u = 1; for (int v : dt) if (v + 1 > u) u = v + 1; return u; }

static int solve() {  // 0 closed, 1 no, 2 limit
  if (++nodes > maxNodes) return 2;
  ll cnt = 0;
  try {
    FarResult r = far_closure(gtm, deltaCell, maxEvents, 1LL << 60, &cnt);
    if (r.status == 0) return 0;
    if (r.status == 2) return 2;
    return 1;
  } catch (NeedEx& e) {
    int u = used(); int lim = min(NMAX, u + 1); bool lim2 = false;
    for (int v = 0; v < lim; v++) {
      dt[e.q * T.A + e.t] = v;
      int s = solve();
      if (s == 0) return 0;
      if (s == 2) lim2 = true;
      if (nodes > maxNodes) { dt[e.q * T.A + e.t] = -1; return 2; }
    }
    dt[e.q * T.A + e.t] = -1;
    return lim2 ? 2 : 1;
  }
}

int main(int argc, char** argv) {
  if (argc < 8) { fprintf(stderr, "usage: tokfar MACHINE MIRROR SCHEME K NMAX MAXEVENTS MAXNODES [out.dfa]\n"); return 2; }
  string M = argv[1]; int mir = atoi(argv[2]); T.init(argv[3], atoi(argv[4])); NMAX = atoi(argv[5]);
  maxEvents = atoll(argv[6]); maxNodes = atoll(argv[7]);
  gtm = far_parse(M, mir);
  int verdict = 2;
  if (getenv("WIN")) {  // window automaton, no search
    WIN = atoi(getenv("WIN")); MODM = getenv("MODM") ? atoi(getenv("MODM")) : 1;
    int base = T.A + ((T.kind == 0 || T.kind == 2) ? 0 : 1); WMOD = 1; for (int i = 0; i < WIN; i++) WMOD *= base;
    NMAX = 0; nodes = 1; ll cnt = 0;
    FarResult r = far_closure(gtm, deltaCell, maxEvents, 1LL << 60, &cnt);
    verdict = r.status;
  } else

  for (int n = 1; n <= NMAX; n++) {  // iterative deepening on the token DFA size
    int keep = NMAX; NMAX = n; dt.assign(n * T.A, -1);
    if (T.kind == 2) dt[0 * T.A + 0] = 0;  // "or": the blank far end emits token 0 from state 0
    ll before = nodes; int s = solve(); NMAX = keep;
    if (s == 0) { verdict = 0; NMAX = n; break; }
    verdict = s;
    fprintf(stderr, "n=%d %s nodes=%lld\n", n, s == 1 ? "exhausted" : "limit", nodes - before);
    if (nodes > maxNodes) break;
  }
  if (verdict != 0) { printf("%s %s %d %s %d NMAX=%d nodes=%lld\n", verdict == 1 ? "NOTFOUND" : "LIMIT", M.c_str(), mir,
                             argv[3], T.K, NMAX, nodes); return 0; }
  // closed: enumerate the reachable cell DFA from state 0 (only transitions the closure can use are defined)
  map<ll, int> idx; vector<ll> ids; vector<array<int,2>> tr;
  idx[0] = 0; ids.push_back(0);
  for (size_t i = 0; i < ids.size(); i++) {
    array<int,2> row{-1, -1};
    for (int b = 0; b < 2; b++) {
      ll to; try { to = deltaCell(ids[i], b); } catch (NeedEx&) { continue; }
      auto it = idx.find(to); if (it == idx.end()) { int k = (int)ids.size(); idx[to] = k; ids.push_back(to); row[b] = k; }
      else row[b] = it->second;
    }
    tr.push_back(row);
  }
  ll cnt = 0; FarResult r = far_closure(gtm, deltaCell, maxEvents, 1LL << 60, &cnt);
  printf("CLOSED %s %d %s %d tokstates=%d cellstates=%zu events=%lld nodes=%lld\n", M.c_str(), mir, argv[3], T.K, NMAX,
         ids.size(), r.events, nodes);
  if (WIN) printf("  window=%d mod=%d\n", WIN, MODM);
  for (int q = 0; q < NMAX; q++) { fprintf(stderr, "  q%d:", q); for (int t = 0; t < T.A; t++) fprintf(stderr, " %d", dt[q*T.A+t]); fprintf(stderr, "\n"); }
  if (argc > 8) {
    FILE* f = fopen(argv[8], "w");
    fprintf(f, "%s %d %zu\n", M.c_str(), mir, ids.size());
    for (auto& row : tr) fprintf(f, "%d %d\n", row[0], row[1]);
    fclose(f);
  }
  return 0;
}
