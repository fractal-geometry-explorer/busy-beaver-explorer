// nearend.cpp: the near-end orbit of the Pascal list machine (astep of lean/End.lean).
//
// What it rests on.  Store the zone nearest letter first.  In a crossing the far part is read from its near end
// outwards, and an even bounce replaces it by its running XOR taken from the near end, so after any number of
// bounces the letters of the far part down to depth d depend only on the letters of the starting zone down to depth
// d.  The frozen word is a stack: what the crossing writes first (from the near end of the old zone) is what the
// growing phase reads last.  In the growing phase a bounce maps the zone Z (far-first index, U = odd class,
// E = even class) to  U'[q] = 1 ^ par(E) ^ XOR_{i>=q} U[i],  E'[q] = XOR_{i<q} E[i];  when the bulk is clean (E = 0
// away from the head) the letters near the head depend only on letters nearer still.  So the nearest K letters of
// the zone at the end of an epoch (E on the last 1, or a crossing that starts without it) are a function of the
// nearest letters at the end of the epoch before, once the short-lived defects (letters of the even class next to
// the head) left over from the far part have died out.  That last step is observed, not proved: this program
// checks it at every epoch by running several random clean far parts and requiring that they agree.
//
// Modes (START as in startlist.cpp: A, C, D, E, or <letters a/b nearest first>:<p>):
//   START=A ./nearend orbit N Kmax R S [seed]
//       exact list machine from the start until the zone has Kmax letters, then N epochs keeping only the nearest
//       (at most Kmax) letters: each epoch is run for S far parts (random clean words of R to R+126 letters, both
//       values of the prefix p); they must give the same events and agree on the next start, of which the common
//       prefix less CUT (64) letters is kept (DUMP=file appends every kept start: epoch, kind, parity, p, letters).  Prints every time E reads the last 1 (as jump.cpp's EVENTS do), and
//       REPEAT when the kept start equals an earlier one on its nearest KC (0.9 Kmax) letters.
//       When the list program has no next state, the real table is run from the tape of that list state (cfg of
//       End.lean) until it halts or is a list state again (E on the last 1, 2-cell letters to its left).
//   START=A ./nearend events N Kmax R S [seed]    only the E events, one per line (for py/nearend_check.py)
//   START=A ./nearend walls N
//       exact list machine for N list steps; at every plain turn that is followed by a plain turn it checks
//       (1) the bounce rule: with the zone Z stored far end first and Zv = Z followed by the differences of 1,s
//           (s the frozen word), the new zone is Z'[0] = 0, Z'[1] = 1 + par(Z), Z'[j+2] = Z'[j] + Zv[j] (mod 2), cut
//           after the first 1 that would be followed by another 1;
//       (2) the wall rule: if the deepest 1 at an even far-first position (a "wall") is d letters from the head, the
//           zone is cut right behind it when the nearest d+1 letters have even parity, and otherwise the wall moves
//           two positions and stays;
//       and prints how long walls live (in bounces) and how deep they get in every epoch.
// Options from the environment, for the other machines of the family:
//   TABLE=<table> TURN=<state>  the table run after a failure and its state at a right turn (default: this machine, E);
//                               the slow twins need HF=40000 or so, since they go on for up to 2*10^8 steps
//   FROM=<file> LOGN=<x>        start at a given epoch end instead of START: the file holds kind (2: E on the last 1,
//                               1: a crossing that starts without it), parity of the zone's length, p, and at least
//                               Kmax letters; the zone has 10^x letters
// g++ -O2 -fopenmp -o nearend nearend.cpp
#include <bits/stdc++.h>
using namespace std;
typedef vector<char> V;
// ---- the byte list machine, as in listmachine.cpp / startlist.cpp (lists nearest letter first) ----
struct St { int k; V w, O, s; int p, r; int zk; }; // k: 0 = T(w,p,s,r), 1 = T2(N = w, O, p, s, r), 2 = EO(W = w; zk: far part O present)
static void sx(int q, const V& ws, V& out) { out.resize(ws.size()); for (size_t i = 0; i < ws.size(); i++) { q ^= ws[i]; out[i] = q; } }
static int par(int q, const V& ws) { for (char a : ws) q ^= a; return q; }
static void rswL(int e, const V& W0, const V& xs, V& W, int& eo, bool& has, V& rest) {
  V acc; size_t i = 0; has = false;
  for (; i < xs.size(); i++) { int x = xs[i]; if (e && !x) { has = true; break; } e ^= x; acc.push_back(e); }
  W.clear(); W.reserve(acc.size() + W0.size()); for (size_t j = acc.size(); j-- > 0;) W.push_back(acc[j]); W.insert(W.end(), W0.begin(), W0.end());
  eo = e; rest.clear(); if (has) rest.assign(xs.begin() + i + 1, xs.end());
}
static void canon(St& st) {
  if (st.k == 1 || (st.k == 2 && st.zk == 1)) {
    size_t z = 0; while (z < st.O.size() && !st.O[z]) z++;
    for (size_t j = 0; j < z; j++) st.w.push_back(0); st.O.erase(st.O.begin(), st.O.begin() + z);
    if (st.O.empty()) { if (st.k == 1) st.k = 0; else st.zk = 0; if (!st.p) st.p = 1; else { st.w.push_back(0); st.p = 0; } }
  }
}
static bool endf(const V& W, int e, int r, int zk, const V& O, int p, St& out, const char*& msg) {
  if (!e && !r) { if (zk == 0) { out = {1, V(), W, V(), p, 1, 0}; return true; } msg = "F reaches the blank end inside a crossing"; return false; }
  if (e && r) { out.k = 2; out.w = W; out.zk = zk; out.O = O; out.p = p; out.s.clear(); out.r = 0; return true; }
  V W2; W2.push_back(0); W2.insert(W2.end(), W.begin(), W.end());
  if (zk == 0) { out = {0, W2, V(), V(), p, 1, 0}; return true; }
  out = {1, W2, O, V(), p, 1, 0}; return true;
}
static bool bounce_plain(const V& w, int p, const V& tail, int r, St& out, const char*& msg) {
  V t; sx(1, w, t); V xs(t.rbegin(), t.rend()); xs.insert(xs.end(), tail.begin(), tail.end());
  V W, rest; int e; bool has; V W0{0}; rswL(0, W0, xs, W, e, has, rest);
  int p2 = p ^ par(1, w);
  if (has) { out = {0, W, V(), rest, p2, r, 0}; return true; }
  return endf(W, e, r, 0, V(), p2, out, msg);
}
static bool bounce_o(const V& N, const V& O, int p, const V& tail, int r, St& out, const char*& msg) {
  int q = par(1, N); V O2;
  if (q) { if (O.empty() || !O[0]) { msg = "odd bounce without a b at the lone 1"; return false; } O2 = O; O2[0] = 0; }
  else { V t; sx(0, O, t); V xs(t.rbegin(), t.rend()); V W1, r1; int e1; bool has; V W0{0}; rswL(0, W0, xs, W1, e1, has, r1);
    if (has || e1) { msg = "even bounce blocked by the far part"; return false; }
    p = p ^ par(0, O); O2 = W1; }
  V t; sx(1, N, t); V xs(t.rbegin(), t.rend()); xs.insert(xs.end(), tail.begin(), tail.end());
  V W2, rest; int e2; bool has; rswL(0, V(), xs, W2, e2, has, rest);
  if (has) { out = {1, W2, O2, rest, p, r, 0}; return true; }
  return endf(W2, e2, r, 1, O2, p, out, msg);
}
static bool step1(St& st, const char*& msg) {
  canon(st); St out; bool ok;
  if (st.k == 0) { V tail{1}; tail.insert(tail.end(), st.s.begin(), st.s.end()); ok = bounce_plain(st.w, st.p, tail, st.r, out, msg); }
  else if (st.k == 1) { V tail{1}; tail.insert(tail.end(), st.s.begin(), st.s.end()); ok = bounce_o(st.w, st.O, st.p, tail, st.r, out, msg); }
  else { if (st.zk == 0) ok = bounce_plain(st.w, st.p, V(), 0, out, msg); else ok = bounce_o(st.w, st.O, st.p, V(), 0, out, msg); }
  if (!ok) return false; st = out; canon(st); return true;
}
// ---- the tape of a list state (cfg of End.lean): cells left of the head nearest first, cells from the head on; state E ----
static const char* M = getenv("TABLE") ? getenv("TABLE") : "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF"; static const int TS = getenv("TURN") ? *getenv("TURN") - 'A' : 4; // the table, and its state at a right turn
static void lt(V& o, int x) { if (x) { o.push_back(0); o.push_back(1); } else { o.push_back(1); o.push_back(1); } }
static void cfgOf(const St& x, V& L, V& R) { L.clear(); R.clear();
  if (x.k == 1) { for (char c : x.w) lt(L, c); L.push_back(1); for (char c : x.O) lt(L, c); if (x.p) L.push_back(1); lt(R, 0); for (char c : x.s) lt(R, c); if (x.r) R.push_back(1); }
  else if (x.k == 0) { for (char c : x.w) lt(L, c); if (x.p) L.push_back(1); lt(R, 0); for (char c : x.s) lt(R, c); if (x.r) R.push_back(1); }
  else { for (char c : x.w) lt(L, c); if (x.zk) { L.push_back(1); for (char c : x.O) lt(L, c); } if (x.p) L.push_back(1); R.push_back(1); } }

static string near16(const V& v) { string t; for (size_t j = 0; j < 16 && j < v.size(); j++) t += char('0' + v[j]); return t; }
struct Start { int type; V v; int par; int p; }; // type 2: EO (E on the last 1, no far part); 1: a crossing that starts without it.  v: zone, nearest first
struct Out { Start next; vector<string> ev; int res = 0; string how; size_t len0 = 0, len1 = 0; }; // res 0: next start; 2: halt; 3: unknown
// Is this state the end of an epoch with a zone of at least `least` letters?  If so return the whole zone.
static bool renewal(const St& y, int prevk, size_t least, Start& o) {
  if (y.k == 2 && y.zk == 0 && y.w.size() >= least) { o = {2, y.w, (int)(y.w.size() & 1), y.p}; return true; }
  if (y.k == 1 && prevk == 0 && y.s.empty() && y.w.size() + y.O.size() >= least) { // made by `endf` from a plain turn: w holds only the 0s `canon` moved over
    for (char c : y.w) if (c) return false;
    V z = y.w; z.insert(z.end(), y.O.begin(), y.O.end()); o = {1, z, (int)(z.size() & 1), y.p}; return true; }
  return false;
}
// One epoch from `cur` with a random clean far part behind the kept letters.
static Out epoch(const Start& cur, size_t R, uint64_t seed, int flip, long HF) {
  mt19937_64 rng(seed); Out o; size_t K = cur.v.size(), n = K + R + (rng() % 64) * 2; if ((n & 1) != (size_t)cur.par) n++;
  V W(n, 0); for (size_t j = 0; j < K; j++) W[j] = cur.v[j];
  for (size_t j = K; j < n; j++) { size_t f = n - 1 - j; W[j] = (f & 1) ? (char)(rng() & 1) : 0; } // clean: far-first even positions are 0
  int p = flip ? 1 - cur.p : cur.p; St y = cur.type == 2 ? St{2, W, V(), V(), p, 0, 0} : St{1, V(), W, V(), p, 1, 0};
  int prevk = cur.type == 2 ? 2 : 0; o.len0 = n; const char* msg = "";
  for (long long c = 0;; c++) { St before = y; int pk = y.k;
    if (!step1(y, msg)) { // no next list state: run the real table from the tape of `before`
      o.how = string("the list program stops (") + msg + ") at bounce " + to_string(c + 1);
      V L, Rr; cfgOf(before, L, Rr); long SZ = (long)(L.size() + Rr.size()) * 4 + (1L << 20); vector<unsigned char> tp(SZ, 0); long h = SZ / 2;
      for (size_t i = 0; i < L.size(); i++) tp[h - 1 - i] = L[i]; for (size_t i = 0; i < Rr.size(); i++) tp[h + i] = Rr[i];
      long lo = h - (long)L.size(), hi = h + (long)Rr.size() - 1, hi0 = hi; int s = TS; long long H = (long long)HF * (hi - lo + 1); o.res = 3;
      for (long long i = 0; i < H; i++) { int cc = tp[h];
        if (s == TS && cc == 1 && h >= hi && i > 0) { // E on the last 1: are the cells to its left 2-cell letters (and at most one prefix 1)?
          V w; long q = h - 1; bool ok = true;
          while (q - 1 >= lo) { int c1 = tp[q], c2 = tp[q - 1]; if (c1 == 1 && c2 == 1) w.push_back(0); else if (c1 == 0 && c2 == 1) w.push_back(1); else { ok = false; break; } q -= 2; }
          int pfx = 0; if (ok && q == lo) { if (tp[q] == 1) pfx = 1; else ok = false; }
          if (ok && w.size() >= K / 2) { o.res = 0; o.how += "; the machine goes on and is a list state again after " + to_string(i) + " steps on this tape";
            o.ev.push_back("back: E reads the last 1, no crossing, near " + near16(w)); o.next = {2, w, (int)(w.size() & 1), pfx}; o.len1 = w.size(); return o; } }
        const char* q = M + s * 7 + cc * 3;
        if (q[0] == '-') { o.res = 2; o.how += string("; the machine HALTS in state ") + char('A' + s) + " reading " + char('0' + cc) + ", " + to_string(hi0 - h) + " cells left of the right end"; return o; }
        tp[h] = q[0] - '0'; h += q[1] == 'R' ? 1 : -1; s = q[2] - 'A'; if (h < lo) lo = h; if (h > hi) hi = h; if (h < 2 || h >= SZ - 2) break; }
      o.how += "; the machine neither halts nor is a list state again within the step limit"; return o; }
    prevk = pk; if (y.k == 2) o.ev.push_back(string("E reads the last 1, ") + (y.zk ? "during a crossing" : "no crossing") + ", near " + near16(y.w));
    if (renewal(y, prevk, K / 2, o.next)) { o.len1 = o.next.v.size(); return o; } }
}
int main(int argc, char** argv) {
  if (argc < 3 || (argc < 6 && string(argv[1]) != "walls")) { fprintf(stderr, "usage: START=A %s orbit|events N Kmax R S [seed]   or   walls N\n", argv[0]); return 1; }
  string mode = argv[1]; long long NE = atoll(argv[2]); size_t Kmax = argc > 3 ? atol(argv[3]) : 0, R = argc > 4 ? atol(argv[4]) : 0; int NS = argc > 5 ? atoi(argv[5]) : 0; uint64_t seed0 = argc > 6 ? atoll(argv[6]) : 1;
  size_t CUT = getenv("CUT") ? atol(getenv("CUT")) : 64, KC = getenv("KC") ? atol(getenv("KC")) : Kmax * 9 / 10; long HF = getenv("HF") ? atol(getenv("HF")) : 2000; bool quiet = mode == "events";
  const char* S = getenv("START"); string spec = S ? S : "A"; V W0; int p0;
  if (spec == "A") { W0 = {1, 0}; p0 = 1; } else if (spec == "C") { W0 = {1, 0, 1, 0}; p0 = 1; } else if (spec == "D") { W0 = {1, 0, 1, 0, 0, 0}; p0 = 0; } else if (spec == "E") { W0 = {1, 0, 1, 0, 0, 0}; p0 = 1; }
  else { size_t c = spec.find(':'); if (c == string::npos) { fprintf(stderr, "bad START\n"); return 1; } for (size_t j = 0; j < c; j++) W0.push_back(spec[j] == 'b'); p0 = atoi(spec.c_str() + c + 1); }
  // exact phase
  St x{2, W0, V(), V(), p0, 0, 0}; int prevk = 2; Start cur; const char* msg = ""; long long i = 0;
  if (mode == "walls") {
    long long rec_ok = 0, rec_bad = 0, okc = 0, badc = 0, J = 0; map<int, long long> life; long curf = -1; int age = 0, maxd = 0;
    for (i = 0; i < NE; i++) { canon(x); St a = x; if (!step1(x, msg)) { printf("the exact list program stops at list step %lld: %s\n", i, msg); break; }
      if (a.k == 2 && !a.zk) { printf("list step %lld: E reads the last 1, zone %zu letters; the epoch had %lld plain turns, deepest wall %d letters from the head\n", i, a.w.size(), J, maxd); J = 0; maxd = 0; }
      if (a.k != 0 || x.k != 0) { if (curf >= 0) life[age]++; curf = -1; age = 0; continue; }
      J++; size_t n = a.w.size(); long d = -1; for (long q = (long)n - 1; q >= 0; q--) if (a.w[q] && (((n - 1 - q) & 1) == 0)) { d = q; break; }
      if (d > maxd) maxd = (int)d;
      V X{1}; X.insert(X.end(), a.s.begin(), a.s.end()); V Zv(n); int pz = 1; for (size_t f = 0; f < n; f++) { Zv[f] = a.w[n - 1 - f]; pz ^= Zv[f]; }
      for (size_t k = 0; k + 1 < X.size(); k++) Zv.push_back(X[k] ^ X[k + 1]);
      V Zp{0, (char)pz}; bool cutd = false; for (size_t j = 0; j < Zv.size(); j++) { if (Zp[j] && Zp[j + 1]) { Zp.pop_back(); cutd = true; break; } Zp.push_back(Zp[j] ^ Zv[j]); }
      if (cutd) { V Zn(x.w.rbegin(), x.w.rend()); if (Zn == Zp) rec_ok++; else rec_bad++; }
      long f0 = d < 0 ? -1 : (long)(n - 1 - d);
      if (d >= 0) { int pr = 0; for (long q = 0; q <= d; q++) pr ^= a.w[q]; size_t n2 = x.w.size(); bool cut = n2 == (size_t)f0 + 2, stays = n2 > (size_t)f0 + 2 && x.w[n2 - 1 - (f0 + 2)] == 1;
        if ((pr == 0 && cut) || (pr == 1 && stays)) okc++; else badc++; }
      size_t n2 = x.w.size(); long d2 = -1; for (long q = (long)n2 - 1; q >= 0; q--) if (x.w[q] && (((n2 - 1 - q) & 1) == 0)) { d2 = q; break; }
      long f2 = d2 < 0 ? -1 : (long)(n2 - 1 - d2); // the deepest wall after the bounce
      if (f0 >= 0 && curf != f0) { if (curf >= 0) life[age]++; curf = f0; age = 1; }
      if (curf >= 0) { if (f2 == curf + 2) { curf = f2; age++; } else { life[age]++; curf = -1; age = 0; } } }
    printf("bounce rule: %lld turns agree, %lld differ; wall rule: %lld turns agree, %lld differ\n", rec_ok, rec_bad, okc, badc);
    long long tot = 0; for (auto& h : life) tot += h.second; long long c = tot; printf("%lld walls; share that lives at least t bounces:", tot); for (auto& h : life) { printf(" %d: %.5f", h.first, (double)c / tot); c -= h.second; } puts(""); return 0; }
  if (const char* fn = getenv("FROM")) { // start at a given epoch end: type parity p letters (nearest first), as DUMP writes them after the epoch number
    ifstream f(fn); string z; f >> cur.type >> cur.par >> cur.p >> z; for (char c : z) cur.v.push_back(c == '1'); if (cur.v.size() < Kmax) { fprintf(stderr, "FROM holds fewer letters than Kmax\n"); return 1; } }
  else for (;; i++) {
    if (x.k == 2) { if (quiet) printf("E reads the last 1, %s, near %s\n", x.zk ? "during a crossing" : "no crossing", near16(x.w).c_str());
      else printf("list step %lld (exact): E reads the last 1, %s, zone %zu letters, near %s\n", i, x.zk ? "during a crossing" : "no crossing", x.w.size(), near16(x.w).c_str()); }
    if (renewal(x, prevk, Kmax, cur)) break;
    prevk = x.k; if (!step1(x, msg)) { printf("the exact list program stops at list step %lld: %s\n", i, msg); return 0; } }
  double logn = log10((double)cur.v.size()); cur.v.resize(Kmax);
  if (getenv("FROM")) { logn = getenv("LOGN") ? atof(getenv("LOGN")) : 0; printf("from the given epoch end, zone 10^%.2f letters: only its nearest %zu letters are kept\n", logn, Kmax); }
  else printf("list step %lld: the zone has 10^%.2f letters; from here on only its nearest %zu letters are kept\n", i, logn, Kmax);
  map<string, long long> seen; long long ep = 0, nrep = 0, firstrep = -1, period = 0;
  for (; ep < NE; ep++) {
    vector<Out> o(NS);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = 0; t < NS; t++) o[t] = epoch(cur, R, seed0 * 1000003ULL + ep * 131 + t, t & 1, HF);
    bool same = true; for (int t = 1; t < NS; t++) if (o[t].ev != o[0].ev || o[t].res != o[0].res || o[t].how.substr(0, o[t].how.find(" after ")) != o[0].how.substr(0, o[0].how.find(" after "))) same = false;
    if (!same) { printf("epoch %lld: the far parts DISAGREE; stopping\n", ep); for (int t = 0; t < NS; t++) { printf("  far part %d: %s |", t, o[t].how.c_str()); for (auto& e : o[t].ev) printf(" %s;", e.c_str()); puts(""); } break; }
    for (auto& e : o[0].ev) { if (quiet) puts(e.c_str()); else printf("epoch %lld: %s\n", ep, e.c_str()); }
    if (o[0].res) { printf("epoch %lld (zone about 10^%.1f letters), for every far part: %s\n", ep, logn, o[0].how.c_str()); ep++; break; }
    if (!o[0].how.empty()) printf("epoch %lld (zone about 10^%.1f letters), for every far part: %s\n", ep, logn, o[0].how.c_str());
    for (int t = 1; t < NS; t++) if (o[t].next.type != o[0].next.type || o[t].next.par != o[0].next.par) same = false;
    size_t lcp = o[0].next.v.size(); for (int t = 1; t < NS; t++) { size_t l = 0; while (l < lcp && l < o[t].next.v.size() && o[t].next.v[l] == o[0].next.v[l]) l++; lcp = l; }
    if (!same || lcp < CUT + 200) { printf("epoch %lld: the next start is not determined (kind and parity %s, common prefix %zu letters); stopping\n", ep, same ? "agree" : "differ", lcp); break; }
    double g = 0; for (int t = 0; t < NS; t++) g += log10((double)o[t].len1 / o[t].len0); logn += g / NS;
    size_t keep = min(Kmax, lcp - CUT); cur = o[0].next; cur.v.resize(keep);
    if (!quiet && getenv("V")) printf("epoch %lld: next start: %s, common prefix %zu letters, kept %zu, zone about 10^%.2f\n", ep, cur.type == 2 ? "E on the last 1" : "crossing without it", lcp, keep, logn);
    if (getenv("DUMP")) { FILE* f = fopen(getenv("DUMP"), "a"); fprintf(f, "%lld %d %d %d ", ep, cur.type, cur.par, cur.p); for (char c : cur.v) fputc('0' + c, f); fputc('\n', f); fclose(f); }
    if (keep >= KC) { string key = string(1, char('0' + cur.type)) + char('0' + cur.par); key.append(cur.v.begin(), cur.v.begin() + KC); auto it = seen.find(key);
      if (it != seen.end()) { if (nrep < 3 && !quiet) printf("REPEAT: the start after epoch %lld equals the start after epoch %lld on its nearest %zu letters\n", ep, it->second, KC); nrep++; if (firstrep < 0) { firstrep = ep; period = ep - it->second; } it->second = ep; }
      else seen[key] = ep; }
    fflush(stdout);
  }
  if (!quiet) { printf("%lld epochs of the near-end orbit", ep); if (nrep) printf("; %lld starts repeat an earlier one, first after epoch %lld, period %lld", nrep, firstrep, period); puts(""); }
  return 0;
}
