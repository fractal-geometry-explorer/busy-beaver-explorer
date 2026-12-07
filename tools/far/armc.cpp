// armc: abstract regular model checking (Bouajjani, Habermehl, Vojnar 2004) for one Turing machine, as a generator of
// FAR certificates for busycoq's checker (verify/CTL.v, module FAR; closure in farclosure.h).
//
// A configuration is a word over 2 + 2*ns letters: tape cells 0/1 and one head letter (q,b).  A set of configurations
// is a DFA over these letters.  Starting from the blank tape, iterate
//     L := alpha_k( L  u  step(L) )
// where step is the one-step relation of the machine (a rational transduction; a move off either end of the word
// adds a blank cell) and alpha_k merges the states of the minimal DFA that accept the same words of length <= k
// (forward), or that are reached by the same words of length <= k (backward, via the reverse).  Merging only grows
// the language, so a fixpoint (step(L) included in L) that contains no halting letter is an inductive invariant.
// It is then turned into a FAR table: the DFA of the reversed language of 0* L 0*, read from the blank far right end
// toward the head (head letters never occur in the right part read by FAR, which starts at the head cell, so the
// head letter is folded: the FAR state after cell b with head state unknown is the set over all q).  The table is
// checked with far_closure, and written as a .dfa file for far_table_coq.py.  Soundness rests on the FAR check only.
//
// usage: armc MACHINE K [mode: letters f,b,p applied in order] [mirror=0] [maxIter=20000] [maxStates=200000] [out.dfa]
//   env: TLIM seconds (600), DSCHED predicate depths for p (2,4,8,12,16), SEEDT/SEEDN sampled run configurations,
//   SEEDW/SEEDCELLS caps on the sample, VERBOSE, DEBUGCUT, MEMB (membership test in B_D, debugging)
// Output: "NONHALT far-closed ..." or "UNKNOWN <reason> ..." (halt-cut: a fixpoint exists only because of the B_D
// cut; halt/halt-abs: the abstraction reached a halting letter; time; cap).  The B_D cut and predicates follow
// Bouajjani et al.'s predicate abstraction; in modes f/b/p refinement is only the ladder DSCHED.
// Mode c: counterexample-guided refinement (ARMC proper).  Bad = B_d (CEG_D0, default 4).  The abstract run L_0 = alpha(seed),
// L_{i+1} = alpha(L_i u step L_i) is stored; when step(L_n) meets Bad, X = that part is traced back (X_i = L_i n pre-or-same(X_{i+1}),
// up to padding).  The first i with X_i empty makes X_{i+1} a new predicate language (alpha keeps a set disjoint from a predicate
// disjoint from it); the run restarts.  CEG_GEN=k: use the coarsest j-merge (j<=k) of X_{i+1} that still misses step(L_i).
// Env CEG_MAXREF caps refinements.  'halt-real' = a seeded real configuration halts; 'stuck' = the predicate was already present.
#include "farclosure.h"
#include <functional>
using namespace std;
typedef vector<int> VI;
static int NS, NL; // machine states, letters
static int tw[8][2], td[8][2], tn[8][2];
static inline int H(int q, int b) { return 2 + 2 * q + b; }
struct DFA { vector<VI> t; vector<char> acc; int start = 0; int n() const { return (int)t.size(); } };
struct NFA { vector<vector<pair<int,int>>> e; vector<char> acc; VI starts; int add(bool a){ e.emplace_back(); acc.push_back(a); return (int)e.size()-1; } };

static DFA determinize(const NFA& N, long long cap, bool& over) {
  DFA D; if (over) { D.t.assign(1, VI(NL, -1)); D.acc.assign(1, 0); return D; }
  map<VI,int> id; vector<VI> sets;
  VI s0 = N.starts; sort(s0.begin(), s0.end()); s0.erase(unique(s0.begin(), s0.end()), s0.end());
  id[s0] = 0; sets.push_back(s0);
  for (size_t i = 0; i < sets.size(); i++) {
    if ((long long)sets.size() > cap) { over = true; DFA E; E.t.assign(1, VI(NL, -1)); E.acc.assign(1, 0); return E; }
    VI S = sets[i]; VI row(NL, -1); bool a = false;
    vector<VI> nx(NL);
    for (int x : S) { if (N.acc[x]) a = true; for (auto& pr : N.e[x]) nx[pr.first].push_back(pr.second); }
    for (int l = 0; l < NL; l++) { auto& v = nx[l]; if (v.empty()) continue; sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
      auto it = id.find(v); if (it == id.end()) { int k = sets.size(); id[v] = k; sets.push_back(v); row[l] = k; } else row[l] = it->second; }
    D.t.push_back(row); D.acc.push_back(a);
  }
  return D;
}
// Moore refinement; rounds<0: to the fixpoint (minimisation).  Dead state (-1) is its own class.  Returns class ids.
static VI moore(const DFA& D, int rounds, int& ncls) {
  int n = D.n(); VI c(n); for (int i = 0; i < n; i++) c[i] = D.acc[i];
  { bool a0 = false, a1 = false; for (int i = 0; i < n; i++) (D.acc[i] ? a1 : a0) = true; ncls = (int)a0 + (int)a1; }
  for (int r = 0; rounds < 0 || r < rounds; r++) {
    map<VI,int> m; VI c2(n);
    for (int i = 0; i < n; i++) { VI key; key.reserve(NL+1); key.push_back(c[i]); for (int l = 0; l < NL; l++) key.push_back(D.t[i][l] < 0 ? -1 : c[D.t[i][l]]);
      auto it = m.find(key); if (it == m.end()) { int k = m.size(); m[key] = k; c2[i] = k; } else c2[i] = it->second; }
    int nc = m.size(); bool same = (nc == ncls); c = c2; ncls = nc; if (same && rounds < 0) break;
  }
  return c;
}
static DFA trim(const DFA& D) { // remove states that cannot reach acceptance, and unreachable ones
  int n = D.n(); vector<VI> rev(n); for (int i = 0; i < n; i++) for (int l = 0; l < NL; l++) if (D.t[i][l] >= 0) rev[D.t[i][l]].push_back(i);
  vector<char> live(n, 0); VI st; for (int i = 0; i < n; i++) if (D.acc[i]) { live[i] = 1; st.push_back(i); }
  while (!st.empty()) { int x = st.back(); st.pop_back(); for (int y : rev[x]) if (!live[y]) { live[y] = 1; st.push_back(y); } }
  DFA E; if (!live[D.start]) { E.t.push_back(VI(NL, -1)); E.acc.push_back(0); return E; }
  VI nid(n, -1); VI q{D.start}; nid[D.start] = 0; E.t.push_back(VI(NL, -1)); E.acc.push_back(D.acc[D.start]);
  for (size_t i = 0; i < q.size(); i++) { int x = q[i]; for (int l = 0; l < NL; l++) { int y = D.t[x][l]; if (y < 0 || !live[y]) continue;
      if (nid[y] < 0) { nid[y] = E.n(); q.push_back(y); E.t.push_back(VI(NL, -1)); E.acc.push_back(D.acc[y]); } E.t[nid[x]][l] = nid[y]; } }
  return E;
}
static DFA minimize(const DFA& D0) {
  DFA D = trim(D0); int nc; VI c = moore(D, -1, nc);
  DFA M; M.t.assign(nc, VI(NL, -1)); M.acc.assign(nc, 0);
  for (int i = 0; i < D.n(); i++) { M.acc[c[i]] = D.acc[i]; for (int l = 0; l < NL; l++) M.t[c[i]][l] = D.t[i][l] < 0 ? -1 : c[D.t[i][l]]; }
  // renumber so that start = 0
  int s = c[D.start]; if (s != 0) { for (auto& r : M.t) for (int& x : r) { if (x == s) x = 0; else if (x == 0) x = s; } swap(M.t[0], M.t[s]); swap(M.acc[0], M.acc[s]); }
  return M;
}
static NFA asNFA(const DFA& D) { NFA N; for (int i = 0; i < D.n(); i++) N.add(D.acc[i]); for (int i = 0; i < D.n(); i++) for (int l = 0; l < NL; l++) if (D.t[i][l] >= 0) N.e[i].push_back({l, D.t[i][l]}); N.starts = {D.start}; return N; }
static NFA reverseN(const DFA& D) { NFA N; for (int i = 0; i < D.n(); i++) N.add(i == D.start); for (int i = 0; i < D.n(); i++) for (int l = 0; l < NL; l++) if (D.t[i][l] >= 0) N.e[D.t[i][l]].push_back({l, i}); for (int i = 0; i < D.n(); i++) if (D.acc[i]) N.starts.push_back(i); return N; }
static DFA quotient(const DFA& D, const VI& c, int nc, long long cap, bool& over) {
  NFA N; for (int i = 0; i < nc; i++) N.add(false);
  set<tuple<int,int,int>> E;
  for (int i = 0; i < D.n(); i++) { if (D.acc[i]) N.acc[c[i]] = 1; for (int l = 0; l < NL; l++) if (D.t[i][l] >= 0) E.insert({c[i], l, c[D.t[i][l]]}); }
  for (auto& [a, l, b] : E) N.e[a].push_back({l, b});
  N.starts = {c[D.start]}; return minimize(determinize(N, cap, over));
}
// L u step(L)
static NFA image(const DFA& D) {
  int n = D.n(); // modes: 0 orig, 1 before, 2 after, 3+q pendingR(q), 3+NS+(q*2+b) expectL(q,b)
  int NM = 3 + NS + 2 * NS; NFA N; for (int i = 0; i < n * NM; i++) N.add(false); int FIN = N.add(true);
  auto id = [&](int s, int m) { return s * NM + m; };
  for (int s = 0; s < n; s++) {
    if (D.acc[s]) { N.acc[id(s, 0)] = 1; N.acc[id(s, 2)] = 1; }
    for (int l = 0; l < NL; l++) { int t = D.t[s][l]; if (t >= 0) N.e[id(s, 0)].push_back({l, id(t, 0)}); }
    for (int a = 0; a < 2; a++) { int t = D.t[s][a]; if (t < 0) continue;
      N.e[id(s, 1)].push_back({a, id(t, 1)}); N.e[id(s, 2)].push_back({a, id(t, 2)});
      for (int q = 0; q < NS; q++) { N.e[id(s, 3 + q)].push_back({H(q, a), id(t, 2)});
        for (int b = 0; b < 2; b++) if (tn[q][b] >= 0 && td[q][b] < 0) N.e[id(s, 1)].push_back({H(tn[q][b], a), id(t, 3 + NS + 2 * q + b)}); } }
    for (int q = 0; q < NS; q++) { if (D.acc[s]) N.e[id(s, 3 + q)].push_back({H(q, 0), FIN });
      for (int b = 0; b < 2; b++) { int t = D.t[s][H(q, b)]; if (t < 0 || tn[q][b] < 0) continue;
        if (td[q][b] > 0) N.e[id(s, 1)].push_back({tw[q][b], id(t, 3 + tn[q][b])});
        else N.e[id(s, 3 + NS + 2 * q + b)].push_back({tw[q][b], id(t, 2)}); } }
  }
  int s0 = D.start; // left move off the left end
  int PRE = N.add(false);
  for (int q = 0; q < NS; q++) for (int b = 0; b < 2; b++) if (tn[q][b] >= 0 && td[q][b] < 0) { int t = D.t[s0][H(q, b)]; if (t < 0) continue;
      int mid = N.add(false); N.e[PRE].push_back({H(tn[q][b], 0), mid}); N.e[mid].push_back({tw[q][b], id(t, 2)}); }
  N.starts = {id(s0, 0), id(s0, 1), PRE};
  return N;
}
static bool haltReach(const DFA& D) { // does some accepted word contain a halting head letter?  (D is trimmed)
  for (int s = 0; s < D.n(); s++) for (int q = 0; q < NS; q++) for (int b = 0; b < 2; b++) if (tn[q][b] < 0 && D.t[s][H(q, b)] >= 0) return true;
  return false;
}
static bool sameLang(const DFA& A, const DFA& B) { // both minimal with start 0: isomorphism check
  if (A.n() != B.n()) return false; VI m(A.n(), -1); VI q{0}; m[0] = 0;
  for (size_t i = 0; i < q.size(); i++) { int x = q[i], y = m[x]; if (A.acc[x] != B.acc[y]) return false;
    for (int l = 0; l < NL; l++) { int a = A.t[x][l], b = B.t[y][l]; if ((a < 0) != (b < 0)) return false; if (a < 0) continue;
      if (m[a] < 0) { m[a] = b; q.push_back(a); } else if (m[a] != b) return false; } }
  return true;
}

// ---- predicates: B_D = configurations (as padded words) that halt within D steps -----------------------------------
static DFA completeDFA(DFA D) { int sink = -1; for (int i = 0; i < D.n(); i++) for (int l = 0; l < NL; l++) if (D.t[i][l] < 0) { if (sink < 0) { sink = D.n(); D.t.push_back(VI(NL, -1)); D.acc.push_back(0); for (int m = 0; m < NL; m++) D.t[sink][m] = sink; } D.t[i][l] = sink; } return D; }
static DFA padClose(const DFA& X, long long cap, bool& over) { // 0* strip(X) 0*: closed under adding and removing blank cells at both ends
  NFA N = asNFA(X); int n = X.n();
  // strip: starts = states reachable from start by 0*, accepting = states that reach acceptance by 0*
  VI st{X.start}; vector<char> in(n, 0); in[X.start] = 1; for (size_t i = 0; i < st.size(); i++) { int y = X.t[st[i]][0]; if (y >= 0 && !in[y]) { in[y] = 1; st.push_back(y); } }
  vector<char> acc(n, 0); for (int i = 0; i < n; i++) { int y = i; for (int k = 0; k <= n && y >= 0; k++) { if (X.acc[y]) { acc[i] = 1; break; } y = X.t[y][0]; } }
  for (int i = 0; i < n; i++) N.acc[i] = acc[i];
  int z0 = N.add(false), z1 = N.add(true); N.e[z0].push_back({0, z0}); for (int s : st) for (auto& pr : N.e[s]) N.e[z0].push_back(pr);
  for (int s : st) if (acc[s]) N.acc[z0] = 1;
  N.e[z1].push_back({0, z1}); for (int i = 0; i < n; i++) if (acc[i]) N.e[i].push_back({0, z1});
  N.starts = st; N.starts.push_back(z0); return minimize(determinize(N, cap, over));
}
struct Rule { int a1, a2, b1, b2; };
static vector<Rule> invRules() { vector<Rule> R;
  for (int q = 0; q < NS; q++) for (int b = 0; b < 2; b++) { if (tn[q][b] < 0) continue; int w = tw[q][b], q2 = tn[q][b];
    for (int c = 0; c < 2; c++) { if (td[q][b] > 0) R.push_back({w, H(q2, c), H(q, b), c}); else R.push_back({H(q2, c), w, c, H(q, b)}); } }
  return R; }
static DFA applyRules(const DFA& D, const vector<Rule>& R, long long cap, bool& over) { // words of D with one rule applied once
  int n = D.n(), NR = R.size(), NM = 2 + NR; NFA N; for (int i = 0; i < n * NM; i++) N.add(false);
  auto id = [&](int s, int m) { return s * NM + m; };
  for (int s = 0; s < n; s++) { if (D.acc[s]) N.acc[id(s, 1)] = 1;
    for (int l = 0; l < NL; l++) { int t = D.t[s][l]; if (t < 0) continue; N.e[id(s, 0)].push_back({l, id(t, 0)}); N.e[id(s, 1)].push_back({l, id(t, 1)}); }
    for (int r = 0; r < NR; r++) { int t = D.t[s][R[r].a1]; if (t >= 0) N.e[id(s, 0)].push_back({R[r].b1, id(t, 2 + r)});
      int u = D.t[s][R[r].a2]; if (u >= 0) N.e[id(s, 2 + r)].push_back({R[r].b2, id(u, 1)}); } }
  N.starts = {id(D.start, 0)}; return minimize(determinize(N, cap, over));
}
static DFA unionDFA(const DFA& A, const DFA& B, long long cap, bool& over) { NFA N = asNFA(A); int off = N.e.size(); NFA M = asNFA(B);
  for (size_t i = 0; i < M.e.size(); i++) { N.add(M.acc[i]); } for (size_t i = 0; i < M.e.size(); i++) for (auto& pr : M.e[i]) N.e[off + i].push_back({pr.first, pr.second + off});
  N.starts.push_back(B.start + off); return minimize(determinize(N, cap, over)); }
static bool memb(const DFA& B, const string& tok) { int x = B.start; for (size_t i = 0; i < tok.size() && x >= 0; i++) { int l; if (tok[i] == '[') { l = H(tok[i + 1] - 'A', tok[i + 2] - '0'); i += 3; } else l = tok[i] - '0'; x = B.t[x][l]; } return x >= 0 && B.acc[x]; }
static DFA badSet(int D, long long cap, bool& over) {
  DFA B; B.t.assign(2, VI(NL, -1)); B.acc = {0, 1}; for (int l = 0; l < NL; l++) { B.t[0][l] = 0; B.t[1][l] = 1; }
  for (int q = 0; q < NS; q++) for (int b = 0; b < 2; b++) if (tn[q][b] < 0) B.t[0][H(q, b)] = 1;
  B = minimize(B); auto R = invRules();
  for (int j = 0; j < D && !over; j++) { DFA P = padClose(applyRules(B, R, cap, over), cap, over); if (over) break; DFA U = unionDFA(B, P, cap, over); if (getenv("VERBOSE")) fprintf(stderr, " bad j=%d n=%d\n", j, U.n()); if (sameLang(U, B)) break; B = U; }
  if (getenv("MEMB")) { string w = getenv("MEMB"); stringstream ss(w); string tok; while (getline(ss, tok, ',')) { int x = B.start; for (size_t i = 0; i < tok.size() && x >= 0; i++) { int l; if (tok[i] == '[') { l = H(tok[i + 1] - 'A', tok[i + 2] - '0'); i += 3; } else l = tok[i] - '0'; x = B.t[x][l]; }
      fprintf(stderr, "member %s: %d\n", tok.c_str(), x >= 0 && B.acc[x]); } }
  return completeDFA(B);
}
// label: for each state s of A, the set of states t of B with L_A(s) n L_B(t) nonempty (A trimmed, B complete)
static vector<vector<uint64_t>> predLabels(const DFA& A, const DFA& B) {
  int n = A.n(), m = B.n(), W = (m + 63) / 64; vector<vector<uint64_t>> lab(n, vector<uint64_t>(W, 0));
  vector<char> good((size_t)n * m, 0); deque<long long> wl;
  for (int s = 0; s < n; s++) if (A.acc[s]) for (int t = 0; t < m; t++) if (B.acc[t]) { good[(size_t)s * m + t] = 1; wl.push_back((long long)s * m + t); }
  vector<vector<VI>> rA(n, vector<VI>(NL)), rB(m, vector<VI>(NL)); // predecessors per letter
  for (int s = 0; s < n; s++) for (int l = 0; l < NL; l++) if (A.t[s][l] >= 0) rA[A.t[s][l]][l].push_back(s);
  for (int t = 0; t < m; t++) for (int l = 0; l < NL; l++) rB[B.t[t][l]][l].push_back(t);
  while (!wl.empty()) { long long x = wl.front(); wl.pop_front(); int s = x / m, t = x % m;
    for (int l = 0; l < NL; l++) { if (rA[s][l].empty()) continue; for (int ps : rA[s][l]) for (int pt : rB[t][l]) { size_t k = (size_t)ps * m + pt; if (!good[k]) { good[k] = 1; wl.push_back(k); } } } }
  for (int s = 0; s < n; s++) for (int t = 0; t < m; t++) if (good[(size_t)s * m + t]) lab[s][t / 64] |= 1ULL << (t % 64);
  return lab;
}
static DFA minusB(const DFA& A, const DFA& B) { // A minus L(B); B complete
  map<pair<int,int>,int> id; vector<pair<int,int>> q; DFA C; id[{A.start, B.start}] = 0; q.push_back({A.start, B.start});
  for (size_t i = 0; i < q.size(); i++) { auto [a, b] = q[i]; VI row(NL, -1);
    for (int l = 0; l < NL; l++) { int x = A.t[a][l]; if (x < 0) continue; pair<int,int> k{x, B.t[b][l]}; auto it = id.find(k);
      if (it == id.end()) { int z = q.size(); id[k] = z; q.push_back(k); row[l] = z; } else row[l] = it->second; }
    C.t.push_back(row); C.acc.push_back(A.acc[a] && !B.acc[b]); }
  return minimize(C);
}
static DFA predQuotientN(const DFA& A, const VI& kcls, const vector<DFA>& Bs, long long cap, bool& over) {
  vector<vector<uint64_t>> lab(A.n()); for (auto& B : Bs) { auto l1 = predLabels(A, B); for (int s = 0; s < A.n(); s++) lab[s].insert(lab[s].end(), l1[s].begin(), l1[s].end()); }
  map<pair<int,vector<uint64_t>>,int> m; VI c(A.n());
  for (int s = 0; s < A.n(); s++) { auto k = make_pair(kcls[s], lab[s]); auto it = m.find(k); if (it == m.end()) { int z = m.size(); m[k] = z; c[s] = z; } else c[s] = it->second; }
  return quotient(A, c, m.size(), cap, over);
}
static DFA predQuotient(const DFA& A, const VI& kcls, const DFA& B, long long cap, bool& over) {
  auto lab = predLabels(A, B); map<pair<int,vector<uint64_t>>,int> m; VI c(A.n());
  for (int s = 0; s < A.n(); s++) { auto k = make_pair(kcls[s], lab[s]); auto it = m.find(k); if (it == m.end()) { int z = m.size(); m[k] = z; c[s] = z; } else c[s] = it->second; }
  return quotient(A, c, m.size(), cap, over);
}

// ---- CEGAR (mode letter 'c') -------------------------------------------------------------------------------------
static DFA intersectDFA(const DFA& A, const DFA& B) { // A trimmed/partial, B complete
  map<pair<int,int>,int> id; vector<pair<int,int>> q; DFA C; id[{A.start, B.start}] = 0; q.push_back({A.start, B.start});
  for (size_t i = 0; i < q.size(); i++) { auto [a, b] = q[i]; VI row(NL, -1);
    for (int l = 0; l < NL; l++) { int x = A.t[a][l]; if (x < 0) continue; pair<int,int> k{x, B.t[b][l]}; auto it = id.find(k);
      if (it == id.end()) { int z = q.size(); id[k] = z; q.push_back(k); row[l] = z; } else row[l] = it->second; }
    C.t.push_back(row); C.acc.push_back(A.acc[a] && B.acc[b]); }
  return minimize(C);
}
static bool emptyDFA(const DFA& D) { for (int i = 0; i < D.n(); i++) if (D.acc[i]) return false; return true; } // D trimmed
// Z(Y) = configurations equal to, or one step before, a configuration of Y, all up to blank padding (complete DFA)
static DFA preClose(const DFA& Y, const vector<Rule>& R, long long cap, bool& over) {
  DFA P = padClose(Y, cap, over); if (over) return P;
  DFA Q = padClose(applyRules(P, R, cap, over), cap, over); if (over) return P;
  return completeDFA(unionDFA(P, Q, cap, over));
}
static bool finiteDFA(const DFA& D) { // D trimmed: no cycle
  int n = D.n(); VI col(n, 0); bool cyc = false;
  function<void(int)> dfs = [&](int x) { col[x] = 1; for (int l = 0; l < NL && !cyc; l++) { int y = D.t[x][l]; if (y < 0) continue; if (col[y] == 1) { cyc = true; return; } if (!col[y]) dfs(y); } col[x] = 2; };
  dfs(D.start); return !cyc; }
static string sample(const DFA& X) { VI par(X.n(), -1), pl(X.n(), -1); VI q{X.start}; vector<char> vis(X.n(), 0); vis[X.start] = 1; int f = -1;
  for (size_t i = 0; i < q.size() && f < 0; i++) { int x = q[i]; if (X.acc[x]) { f = x; break; } for (int l = 0; l < NL; l++) { int y = X.t[x][l]; if (y >= 0 && !vis[y]) { vis[y] = 1; par[y] = x; pl[y] = l; q.push_back(y); } } }
  string w; for (int x = f; x >= 0 && x != X.start; x = par[x]) { int l = pl[x]; w = (l < 2 ? string(1, '0' + l) : string("[") + char('A' + (l - 2) / 2) + char('0' + (l - 2) % 2) + "]") + w; }
  return w; }
// Seed: real configurations of the run (every SEEDT/SEEDN steps up to SEEDT), as words between the extreme cells
static DFA seedSet(long long T, int N) {
  DFA D; D.t.push_back(VI(NL, -1)); D.acc.push_back(0);
  auto add = [&](const VI& w) { int s = 0; for (int l : w) { if (D.t[s][l] < 0) { D.t[s][l] = D.n(); D.t.push_back(VI(NL, -1)); D.acc.push_back(0); } s = D.t[s][l]; } D.acc[s] = 1; };
  add(VI{H(0, 0)});
  if (T <= 0 || N <= 0) return D;
  long long seedW = getenv("SEEDW") ? atoll(getenv("SEEDW")) : 3000, seedCells = getenv("SEEDCELLS") ? atoll(getenv("SEEDCELLS")) : 2000000;
  vector<char> tape(1 << 22, 0); long long p = 1 << 21, lo = p, hi = p; int q = 0; long long every = max(1LL, T / N);
  for (long long i = 1; i <= T; i++) { int b = tape[p]; if (tn[q][b] < 0) break; tape[p] = tw[q][b]; p += td[q][b]; q = tn[q][b];
    if (p < 1 || p >= (1 << 22) - 1) break; lo = min(lo, p); hi = max(hi, p);
    if (i % every == 0 && hi - lo < seedW && D.n() < seedCells) { VI w; for (long long x = lo; x <= hi; x++) w.push_back(x == p ? H(q, tape[x]) : tape[x]); add(w); } }
  // the trie is acyclic: minimise by hash-consing from the leaves (children have larger ids than parents)
  int n = D.n(); VI cls(n, -1); map<VI,int> hc; for (int i = n - 1; i >= 0; i--) { VI key{D.acc[i]}; for (int l = 0; l < NL; l++) key.push_back(D.t[i][l] < 0 ? -1 : cls[D.t[i][l]]);
    auto it = hc.find(key); if (it == hc.end()) { int k = hc.size(); hc[key] = k; cls[i] = k; } else cls[i] = it->second; }
  DFA M; int nc = hc.size(); M.t.assign(nc, VI(NL, -1)); M.acc.assign(nc, 0);
  for (auto& [key, k] : hc) { M.acc[k] = key[0]; for (int l = 0; l < NL; l++) M.t[k][l] = key[1 + l]; }
  M.start = cls[0]; return minimize(M);
}
int main(int argc, char** argv) {
  string M = argv[1]; int K = atoi(argv[2]); string mode = argc > 3 ? argv[3] : "f"; int mir = argc > 4 ? atoi(argv[4]) : 0;
  long long maxIt = argc > 5 ? atoll(argv[5]) : 20000; long long cap = argc > 6 ? atoll(argv[6]) : 200000; string out = argc > 7 ? argv[7] : "";
  FarTM T = far_parse(M, mir); NS = T.ns; NL = 2 + 2 * NS;
  for (int q = 0; q < NS; q++) for (int b = 0; b < 2; b++) { tw[q][b] = T.w[q][b]; td[q][b] = T.d[q][b]; tn[q][b] = T.n[q][b]; }
  double tlim = getenv("TLIM") ? atof(getenv("TLIM")) : 600; auto t0 = chrono::steady_clock::now();
  // CEGAR-lite: mode 'p' uses predicate labels from B_D (configurations halting within D steps); a spurious halt
  // raises D along DSCHED and restarts.
  vector<int> dsched{0}; if (mode.find('p') != string::npos) { dsched.clear(); const char* e = getenv("DSCHED"); string ds = e ? e : "2,4,8,12,16";
    stringstream ss(ds); string tok; while (getline(ss, tok, ',')) dsched.push_back(atoi(tok.c_str())); }
  DFA L; int it = 0; string why = "limit"; bool over = false; int Dused = 0; int itTot = 0;
  DFA seed0 = seedSet(getenv("SEEDT") ? atoll(getenv("SEEDT")) : 0, getenv("SEEDN") ? atoi(getenv("SEEDN")) : 0);
  if (getenv("VERBOSE")) fprintf(stderr, "seed states=%d t=%.1f\n", seed0.n(), chrono::duration<double>(chrono::steady_clock::now() - t0).count());
  int nref = 0; long long predStates = 0;
  if (mode.find('c') != string::npos) { // CEGAR: predicates from spurious halting traces instead of the B_D ladder
    dsched.clear(); int d0 = getenv("CEG_D0") ? atoi(getenv("CEG_D0")) : 4; int maxRef = getenv("CEG_MAXREF") ? atoi(getenv("CEG_MAXREF")) : 100000;
    DFA Bd = badSet(d0, cap, over); auto R = invRules(); vector<DFA> preds{Bd}; Dused = d0;
    auto alpha = [&](const DFA& A) { int nc; VI cl = moore(A, K, nc); return predQuotientN(A, cl, preds, cap, over); };
    auto tsec = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    if (over) why = "cap-bad";
    while (!over) {
      vector<DFA> hist; L = seed0.n() > 2 ? alpha(seed0) : seed0; hist.push_back(L); DFA Y; bool cex = false; why = "limit";
      for (it = 0; it < maxIt; it++, itTot++) {
        DFA I = minimize(determinize(image(L), cap, over)); if (over) { why = "cap"; break; }
        DFA XI = intersectDFA(I, Bd); if (!emptyDFA(XI)) { Y = XI; cex = true; break; }
        DFA A = alpha(I); if (over) { why = "cap"; break; }
        if (!emptyDFA(intersectDFA(A, Bd))) { why = "abs-bad"; break; } // cannot happen (predicate languages lemma)
        if (sameLang(A, L)) { why = sameLang(I, L) ? "fix" : "fix-mismatch"; break; }
        L = A; hist.push_back(A);
        if (tsec() > tlim) { why = "time"; break; }
      }
      if (!cex) break;
      // backward: X_{n-1} = hist[n-1] n preClose(Y), X_i = hist[i] n preClose(X_{i+1}); first empty X_i gives predicate X_{i+1}
      double tb0 = tsec(); int n = hist.size(); DFA X = Y; int at = -2;
      for (int i = n - 1; i >= 0; i--) { DFA Xi = intersectDFA(hist[i], preClose(X, R, cap, over)); if (over) break;
        if (emptyDFA(Xi)) { at = i; break; } X = Xi; if (tsec() > tlim) break; }
      if (over) { why = "cap"; break; }
      if (tsec() > tlim) { why = "time"; break; }
      if (at == -2) { // X = X_0 within alpha(seed): genuine if a seed configuration is in it
        if (!emptyDFA(intersectDFA(seed0, completeDFA(padClose(X, cap, over))))) { why = "halt-real"; fprintf(stderr, "real halting seed config: %s\n", sample(intersectDFA(seed0, completeDFA(padClose(X, cap, over)))).c_str()); break; }
        at = -1; }
      DFA P = completeDFA(padClose(X, cap, over)); if (over) { why = "cap"; break; }
      int genk = -1;
      if (getenv("CEG_GEN")) { // generalise: coarsest k-merge of X (k = 0..CEG_GEN) whose padded language still misses the concrete step set
        DFA S = at >= 0 ? minimize(determinize(image(hist[at]), cap, over)) : seed0;
        for (int kk = 0; kk <= atoi(getenv("CEG_GEN")) && !over; kk++) { int nc; VI cl = moore(X, kk, nc); if (nc >= X.n()) break;
          DFA G = quotient(X, cl, nc, cap, over); if (over) break; DFA PG = completeDFA(padClose(G, cap, over)); if (over) break;
          if (emptyDFA(intersectDFA(S, PG))) { P = PG; genk = kk; break; } }
        if (over) { why = "cap"; break; } }
      bool dup = false; for (auto& Q : preds) if (sameLang(minimize(Q), minimize(P))) dup = true;
      if (dup) { why = "stuck"; break; }
      preds.push_back(P); nref++; predStates += P.n();
      if (getenv("VERBOSE")) fprintf(stderr, "ref %d: cex len %d (back %.2fs, hist %d, L %d st), split after L_%d, pred states %d gen %d %s (e.g. %s), t=%.1f\n", nref, n - at, tsec() - tb0, n, hist.back().n(), at + 1, P.n(), genk, finiteDFA(X) ? "finite" : "infinite", sample(X).c_str(), tsec());
      if (nref >= maxRef) { why = "maxref"; break; }
    }
  }
  for (int D : dsched) {
    Dused = D; DFA B; if (mode.find('p') != string::npos) { B = badSet(D, cap, over); if (over) { why = "cap-bad"; break; } }
    L = seed0; // the word (A,0) and sampled configurations
    auto abstractL = [&](DFA A) { for (char c : mode) { int nc; if (c == 'f') { VI cl = moore(A, K, nc); A = quotient(A, cl, nc, cap, over); }
        else if (c == 'p') { VI cl = moore(A, K, nc); A = predQuotient(A, cl, B, cap, over); }
        else if (c == 'b') { DFA R = minimize(determinize(reverseN(A), cap, over)); if (over) break; VI cl = moore(R, K, nc); R = quotient(R, cl, nc, cap, over); if (over) break; A = minimize(determinize(reverseN(R), cap, over)); }
        if (over) break; } return A; };
    if (L.n() > 2) L = abstractL(L);
    if (mode.find('p') != string::npos && !getenv("NOCUT")) L = minusB(L, B);
    why = "limit";
    for (it = 0; it < maxIt; it++, itTot++) {
      DFA I = minimize(determinize(image(L), cap, over)); if (over) { why = "cap"; break; }
      if (haltReach(I)) { why = "halt"; break; }
      DFA A = abstractL(I);
      if (over) { why = "cap"; break; }
      if (haltReach(A)) { why = "halt-abs"; break; }
      if (mode.find('p') != string::npos && !getenv("NOCUT")) A = minusB(A, B);
      if (sameLang(A, L)) { if (sameLang(I, L)) why = "fix"; else { why = "halt-cut";
          if (getenv("DEBUGCUT")) { DFA X = minusB(I, completeDFA(L)); // configurations of step(L) outside L: print one
            VI par(X.n(), -1), pl(X.n(), -1); VI q{0}; vector<char> vis(X.n(), 0); vis[0] = 1; int f = -1;
            for (size_t i = 0; i < q.size() && f < 0; i++) { int x = q[i]; if (X.acc[x]) { f = x; break; } for (int l = 0; l < NL; l++) { int y = X.t[x][l]; if (y >= 0 && !vis[y]) { vis[y] = 1; par[y] = x; pl[y] = l; q.push_back(y); } } }
            string w; for (int x = f; x > 0; x = par[x]) { int l = pl[x]; w = (l < 2 ? string(1, '0' + l) : string("[") + char('A' + (l - 2) / 2) + char('0' + (l - 2) % 2) + "]") + w; }
            fprintf(stderr, "escaping config: %s\n", w.c_str()); } }
        break; }
      L = A;
      if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > tlim) { why = "time"; break; }
    }
    if (getenv("VERBOSE")) fprintf(stderr, "D=%d %s it=%d states=%d bad=%d t=%.1f\n", D, why.c_str(), it, L.n(), B.n(), chrono::duration<double>(chrono::steady_clock::now() - t0).count());
    if (why != "halt" && why != "halt-abs" && why != "halt-cut") break;
  }
  if (why != "fix") { printf("%s UNKNOWN %s K=%d mode=%s mir=%d D=%d it=%d states=%d ref=%d predstates=%lld\n", M.c_str(), why.c_str(), K, mode.c_str(), mir, Dused, it, L.n(), nref, predStates); return 1; }
  // Invariant found.  Right parts: words over {0,1} read from the far end.  P = reverse of 0* L 0*, restricted to the
  // part right of the head (head letter folded in by quantifying over q in the FAR check through the left context).
  // Build DFA R over letters 0/1 for the set of right parts r such that x (q,b) r' ... : the FAR state of a right part
  // is the set of states of rev-DFA(L0) reached on it, where L0 = 0* L 0*.
  NFA N0 = asNFA(L); { int z = N0.add(false); N0.e[z].push_back({0, z}); for (auto& pr : N0.e[L.start]) N0.e[z].push_back(pr); if (L.acc[L.start]) N0.acc[z] = 1; N0.starts = {L.start, z};
    for (int s = 0; s < L.n(); s++) if (L.acc[s]) N0.e[s].push_back({0, s}); }
  DFA L0 = minimize(determinize(N0, cap, over));
  DFA R = minimize(determinize(reverseN(L0), cap, over)); // reads configurations right to left
  // FAR DFA: state = R-state after reading cells (0/1) from the far end; stabilise the blank start.
  int s = 0; set<int> seen; while (!seen.count(s)) { seen.insert(s); int y = R.t[s][0]; if (y < 0) break; s = y; }
  int z = s; for (int i = 0; i < 64 && R.t[z][0] >= 0 && R.t[z][0] != z; i++) z = R.t[z][0];
  if (R.t[z][0] != z) { printf("%s UNKNOWN fix-but-no-blank-fixpoint K=%d mode=%s mir=%d it=%d states=%d\n", M.c_str(), K, mode.c_str(), mir, it, L.n()); return 1; }
  // FAR state = (R-state of the cells beyond the last one read, last cell read): this fixes both the plain reading and
  // the head reading of the last cell, which FAR's delta must serve at once.
  map<pair<int,int>,int> fid; vector<pair<int,int>> fs; fid[{z,0}] = 0; fs.push_back({z,0}); vector<array<int,2>> ft;
  for (size_t i = 0; i < fs.size(); i++) { array<int,2> row; auto [p, c] = fs[i]; int y = R.t[p][c];
    for (int b = 0; b < 2; b++) { if (y < 0) { row[b] = -1; continue; } pair<int,int> k{y, b};
      auto f = fid.find(k); if (f == fid.end()) { int n = fs.size(); fid[k] = n; fs.push_back(k); row[b] = n; } else row[b] = f->second; } ft.push_back(row); }
  int nF = ft.size(); int SINK = nF; long long cnt = nF + 1;
  auto delta = [&](long long r, int b) -> long long { if (r >= nF) return SINK; int y = ft[r][b]; return y < 0 ? SINK : y; };
  FarResult res = far_closure(T, delta, 50000000, 10000000, &cnt);
  const char* st[] = {"NONHALT far-closed", "UNKNOWN far-fail", "UNKNOWN far-limit"};
  printf("%s %s K=%d mode=%s mir=%d D=%d it=%d invstates=%d far=%d events=%lld ref=%d\n", M.c_str(), st[res.status], K, mode.c_str(), mir, Dused, it, L.n(), nF, res.events, nref);
  if (res.status == 0 && out.size()) { FILE* f = fopen(out.c_str(), "w"); fprintf(f, "%s %d %d\n", M.c_str(), mir, nF); for (auto& r : ft) fprintf(f, "%d %d\n", r[0], r[1]); fclose(f); }
  return res.status == 0 ? 0 : 1;
}
