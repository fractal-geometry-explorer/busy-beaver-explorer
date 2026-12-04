// blkfar: busycoq FAR search whose DFA reads the abstracted side of the tape as DeepMind-style stack BLOCKS.
//
// A stack reduction (cryptids HasStackReduction) writes each half-tape as blocks dSym^(stride*a+offset) sSym^(sep+b%maxSep).
// Here the cell DFA handed to the FAR closure (farclosure.h) is a fixed block tokenizer times a token DFA:
//   reading from the blank far end toward the head, each maximal run closes a token when the symbol changes:
//     a dSym run of length n  -> digit token: n exact if n < KD, else KD + (n-KD) mod MD  (MD a multiple of the stride
//                                 keeps a = (n-offset)/stride mod MD/stride); the infinite blank run (dSym=0) is token 0
//     an sSym run of length n -> separator token min(n, KS)
//   so a token DFA sees the digit values of the reduction modulo MD, which is how the reductions' residue shields
//   (b % 3, a mod-4 weight, ...) are stated.
// Token DFA: WIN=w  -> state = last w tokens, plus optional non-local summaries of the whole far part: number of digit
//   tokens mod MODM, set of token classes seen (MASK=1), digit accumulator acc*SUMB + n mod SUMM (SUMM must divide MD);
//   otherwise lazy DFS over token DFAs
// with at most NMAX states (iterative deepening), as tools/far/tokfar.cpp.
// Every certificate is still an ordinary cell-level DFA, so far_table_coq.py writes the Coq file unchanged.
//
// usage: blkfar MACHINE MIRROR DSYM KD MD KS NMAX MAXEVENTS MAXNODES [out.dfa]   (env WIN, MODM, MASK, SUMM, SUMB)
// Results of 4 December 2026 (benchmark of 127 decided holdouts): no closure, no wrong verdict; see tools/far/README.md.
#include "farclosure.h"
using namespace std;
typedef long long ll;
static int DS, KD, MD, KS, ND, A, P;  // ND digit classes (0 = blank run), A tokens, P tokenizer states
// tokenizer state c: 0..ND-1 = inside a dSym run of class c ; ND..ND+KS-1 = inside an sSym run of length class (c-ND+1)
static inline int dnext(int c) { if (c == 0) return 0; if (c < KD) return c + 1; return KD + ((c - KD + 1) % MD); }
static int cinit;
static inline pair<int,int> tstep(int c, int b) {  // -> (new c, token or -1)
  bool inD = c < ND;
  if (b == DS) { if (inD) return {dnext(c), -1}; return {1, ND + (c - ND)}; }        // sep run closes: token ND+len-1
  else { if (!inD) return {ND + min(c - ND + 1, KS - 1), -1}; return {ND, c}; }      // digit run closes: token c
}
struct NeedEx { int q, t; };
static int NMAX; static vector<int> dt; static ll nodes = 0, maxNodes, maxEvents; static FarTM gtm;
static int WIN = 0, MODM = 1, MASK = 0, SUMM = 1, SUMB = 1; static ll WMOD = 1;
// extra window-state components (non-local summaries of the far part): set of token classes seen (MASK=1),
// digit-value accumulator acc = acc*SUMB + n mod SUMM (n known mod SUMM when SUMM | MD or the class is exact)
static inline int dval(int tok) { return tok < KD ? tok : KD + (tok - KD); }
static inline ll winStep(ll q, int tok) {
  int m = q % MODM; q /= MODM; int sacc = q % SUMM; q /= SUMM; ll mask = 0; if (MASK) { mask = q % (1LL << A); q /= (1LL << A); }
  ll w = q;
  ll w2 = (w * (A + 1) + tok + 1) % WMOD;
  int m2 = m, s2 = sacc;
  if (tok < ND) { m2 = (m + 1) % MODM; if (tok > 0) s2 = (int)(((ll)sacc * SUMB + dval(tok)) % SUMM); }
  if (MASK) mask |= 1LL << tok;
  ll r = w2; if (MASK) r = r * (1LL << A) + mask; r = r * SUMM + s2; return r * MODM + m2;
}
static inline ll cid(ll q, int c) { return q * P + ((c - cinit + P) % P); }
static inline void dec(ll id, ll& q, int& c) { q = id / P; c = (int)((id % P + cinit) % P); }
static ll deltaCell(ll r, ll b) {
  ll q; int c; dec(r, q, c);
  auto [c2, tok] = tstep(c, (int)b);
  ll q2 = q;
  if (tok >= 0 && WIN > 0) q2 = winStep(q, tok);
  else if (tok >= 0) { int v = dt[q * A + tok]; if (v < 0) throw NeedEx{(int)q, tok}; q2 = v; }
  return cid(q2, c2);
}
static int used() { int u = 1; for (int v : dt) if (v + 1 > u) u = v + 1; return u; }
static int solve() {
  if (++nodes > maxNodes) return 2;
  ll cnt = 0;
  try {
    FarResult r = far_closure(gtm, deltaCell, maxEvents, 1LL << 60, &cnt);
    return r.status == 0 ? 0 : (r.status == 2 ? 2 : 1);
  } catch (NeedEx& e) {
    int u = used(); int lim = min(NMAX, u + 1); bool lim2 = false;
    for (int v = 0; v < lim; v++) {
      dt[e.q * A + e.t] = v; int s = solve();
      if (s == 0) return 0; if (s == 2) lim2 = true;
      if (nodes > maxNodes) { dt[e.q * A + e.t] = -1; return 2; }
    }
    dt[e.q * A + e.t] = -1; return lim2 ? 2 : 1;
  }
}
int main(int argc, char** argv) {
  if (argc < 10) { fprintf(stderr, "usage: blkfar MACHINE MIRROR DSYM KD MD KS NMAX MAXEVENTS MAXNODES [out.dfa]\n"); return 2; }
  string M = argv[1]; int mir = atoi(argv[2]); DS = atoi(argv[3]); KD = atoi(argv[4]); MD = atoi(argv[5]); KS = atoi(argv[6]);
  NMAX = atoi(argv[7]); maxEvents = atoll(argv[8]); maxNodes = atoll(argv[9]);
  if (KD < 1 || MD < 1 || KS < 1) return 2;
  ND = KD + MD; A = ND + KS; P = ND + KS;
  cinit = DS == 0 ? 0 : ND + KS - 1;   // blank far end: an infinite dSym run (class 0) or a capped sSym run
  gtm = far_parse(M, mir);
  int verdict = 2;
  if (getenv("WIN")) {
    WIN = atoi(getenv("WIN")); MODM = getenv("MODM") ? atoi(getenv("MODM")) : 1; MASK = getenv("MASK") ? atoi(getenv("MASK")) : 0;
    SUMM = getenv("SUMM") ? atoi(getenv("SUMM")) : 1; SUMB = getenv("SUMB") ? atoi(getenv("SUMB")) : 1;
    WMOD = 1; for (int i = 0; i < WIN; i++) WMOD *= (A + 1);
    NMAX = 0; nodes = 1; ll cnt = 0;
    verdict = far_closure(gtm, deltaCell, maxEvents, 1LL << 60, &cnt).status;
  } else
    for (int n = 1; n <= NMAX; n++) {
      int keep = NMAX; NMAX = n; dt.assign(n * A, -1);
      ll before = nodes; int s = solve(); NMAX = keep;
      if (s == 0) { verdict = 0; NMAX = n; break; }
      verdict = s;
      fprintf(stderr, "n=%d %s nodes=%lld\n", n, s == 1 ? "exhausted" : "limit", nodes - before);
      if (nodes > maxNodes) break;
    }
  const char* tag = getenv("WIN") ? "win" : "dfs";
  if (verdict != 0) { printf("%s %s %d d%d K%d M%d S%d %s w%d m%d nodes=%lld\n", verdict == 1 ? "NOTFOUND" : "LIMIT", M.c_str(), mir,
                             DS, KD, MD, KS, tag, WIN, MODM, nodes); return 0; }
  map<ll, int> idx; vector<ll> ids; vector<array<int,2>> tr; idx[0] = 0; ids.push_back(0);
  // the FAR DFA starts in state id 0 = blank far end; cid(q=0, cinit) == 0 by construction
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
  printf("CLOSED %s %d d%d K%d M%d S%d %s w%d m%d mask%d sum%d,%d tokstates=%d cellstates=%zu events=%lld\n", M.c_str(), mir, DS, KD, MD, KS,
         tag, WIN, MODM, MASK, SUMM, SUMB, NMAX, ids.size(), r.events);
  if (argc > 10) { FILE* f = fopen(argv[10], "w"); fprintf(f, "%s %d %zu\n", M.c_str(), mir, ids.size());
    for (auto& row : tr) fprintf(f, "%d %d\n", row[0], row[1]); fclose(f); }
  return 0;
}
