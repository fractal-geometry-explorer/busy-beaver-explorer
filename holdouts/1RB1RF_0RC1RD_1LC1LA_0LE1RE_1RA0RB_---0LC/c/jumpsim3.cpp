// jumpsim3: exact accelerated run of 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC, with counts of any size.
//
// It runs an equivalent table in the state names of ../../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/epochsim.cpp, from
// which the run-length tape, the big integers and the first jump are taken.  C, D, E, F are this machine's D, E, B, C; a sweep that
// erases a run of 1s keeps its state; G, H carry the rest of E0 = 1RA; I is the start.  py/same_run.py compares the two tables.
// Jumps: the counter in front of the wall counts in base 4 (digits as pairs of blocks) in three phases, told apart by how the head
// turns at its right end.  An increment takes 2, 2 or 4 cells there; each jump goes to the word 2...21 of the digits that change.
// The jumps are tested, not proved: `check` replays the first N short enough ones step by step.
//
// usage: jumpsim3 run MOVES           from blank tape: record counters, and what follows the 0 whenever E reads one
//        jumpsim3 check MOVES N       the same, replaying N jumps of the last two kinds and all short ones of the first until then
//        jumpsim3 random MOVES T SEED KIND   T made-up tapes: right side = gaps and marks 1^6 (KIND 0) or gaps and runs of 2 to 13 (4)
//        jumpsim3 tape MOVES g1 m1 g2 m2 ..   the tape 1 1 1 0 1 D>0 0^g1 1^m1 0^g2 1^m2 ... (this machine, state D)
//        jumpsim3 restarts MOVES     the run from blank tape, printing the right side at each restart (1 1 1 0 1 D>0): zeros ^ones ...
//        jumpsim3 stack MOVES O1 O2 W         the tape of move 5,150 of the run (E on blank tape) with its outermost block 12 replaced
//                                    by each length O1..O2 and its last wall 1916 by W
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std;

struct Big { // nonnegative bigint, base 2^32
  vector<uint32_t> d; // little endian, no leading zeros
  Big() {}
  Big(uint64_t v) { while (v) { d.push_back((uint32_t)v); v >>= 32; } }
  bool zero() const { return d.empty(); }
  bool small() const { return d.size() <= 1; }
  uint64_t lo() const { uint64_t v = 0; if (d.size() > 0) v = d[0]; if (d.size() > 1) v |= (uint64_t)d[1] << 32; return v; }
  bool fits64() const { return d.size() <= 2; }
  void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
};
static int cmp(const Big &a, const Big &b) {
  if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
  for (int i = (int)a.d.size() - 1; i >= 0; i--) if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
  return 0;
}
static Big add(const Big &a, const Big &b) {
  Big r; size_t n = max(a.d.size(), b.d.size()); r.d.resize(n + 1); uint64_t c = 0;
  for (size_t i = 0; i < n; i++) { uint64_t s = c; if (i < a.d.size()) s += a.d[i]; if (i < b.d.size()) s += b.d[i]; r.d[i] = (uint32_t)s; c = s >> 32; }
  r.d[n] = (uint32_t)c; r.trim(); return r;
}
static Big sub(const Big &a, const Big &b) { // a >= b
  Big r; r.d.resize(a.d.size()); int64_t c = 0;
  for (size_t i = 0; i < a.d.size(); i++) { int64_t s = (int64_t)a.d[i] - c - (i < b.d.size() ? (int64_t)b.d[i] : 0); if (s < 0) { s += (1LL << 32); c = 1; } else c = 0; r.d[i] = (uint32_t)s; }
  r.trim(); return r;
}
static Big mulsmall(const Big &a, uint32_t m) {
  Big r; r.d.resize(a.d.size() + 1); uint64_t c = 0;
  for (size_t i = 0; i < a.d.size(); i++) { uint64_t s = (uint64_t)a.d[i] * m + c; r.d[i] = (uint32_t)s; c = s >> 32; }
  r.d[a.d.size()] = (uint32_t)c; r.trim(); return r;
}
static Big divsmall(const Big &a, uint32_t m, uint32_t *rem = nullptr) {
  Big r; r.d.resize(a.d.size()); uint64_t c = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; i--) { uint64_t s = (c << 32) | a.d[i]; r.d[i] = (uint32_t)(s / m); c = s % m; }
  if (rem) *rem = (uint32_t)c; r.trim(); return r;
}
static Big pow4(int k) { Big r(1); r.d.assign(k / 16 + 1, 0); r.d[k / 16] = 1u << (2 * (k % 16)); r.trim(); return r; }
static string tostr(const Big &a) {
  if (a.zero()) return "0";
  string s; Big x = a; while (!x.zero()) { uint32_t r; x = divsmall(x, 1000000000u, &r); char buf[16]; if (x.zero()) snprintf(buf, 16, "%u", r); else snprintf(buf, 16, "%09u", r); s = string(buf) + s; }
  return s;
}
static double log2b(const Big &a) { if (a.zero()) return -1; double v = 0; int n = a.d.size(); v = a.d[n - 1]; if (n > 1) v = v * 4294967296.0 + a.d[n - 2]; return log2(v) + 32.0 * (n > 1 ? n - 2 : n - 1); }
static string fm(const Big &a) { if (a.fits64() && a.lo() < 1000000) return tostr(a); char b[32]; snprintf(b, 32, "~2^%.2f", log2b(a)); return b; }

// run: symbol + count. Most counts small: keep uint64 fast path + Big when needed.
struct Run { int sym; bool big; uint64_t c; Big B; };
static bool rgt(const Run &r, uint64_t v) { return r.big || r.c > v; }

static const bool EXACT = false;
int T_w[9][2], T_d[9][2], T_q[9][2]; bool T_h[9][2];
vector<Run> Lt, Rt; int h = 0, st = 0;
uint64_t jumps = 0, macro = 0;

static void pushn(vector<Run> &S, int sym, uint64_t n) {
  if (n == 0) return;
  if (!S.empty() && S.back().sym == sym) { Run &t = S.back(); if (t.big) t.B = add(t.B, Big(n)); else { if (t.c > (1ULL << 62) || n > (1ULL << 62)) { t.big = true; t.B = add(Big(t.c), Big(n)); } else t.c += n; } }
  else { Run r; r.sym = sym; r.big = false; r.c = n; S.push_back(r); }
}
static void pushB(vector<Run> &S, int sym, const Big &n) {
  if (n.zero()) return;
  if (n.fits64() && n.lo() < (1ULL << 62)) { pushn(S, sym, n.lo()); return; }
  if (!S.empty() && S.back().sym == sym) { Run &t = S.back(); Big cur = t.big ? t.B : Big(t.c); t.big = true; t.B = add(cur, n); }
  else { Run r; r.sym = sym; r.big = true; r.c = 0; r.B = n; S.push_back(r); }
}
static int pop1(vector<Run> &S) {
  if (S.empty()) return 0;
  Run &t = S.back(); int sym = t.sym;
  if (t.big) { t.B = sub(t.B, Big(1)); if (t.B.fits64() && t.B.lo() < (1ULL << 62)) { t.c = t.B.lo(); t.big = false; t.B.d.clear(); } }
  else t.c--;
  if (!t.big && t.c == 0) S.pop_back();
  return sym;
}
static Big cnt(const Run &r) { return r.big ? r.B : Big(r.c); }

// digit encodings: Rl d = (a,b) ones read outward from head
static int ABd(uint64_t a, uint64_t b) { // returns digit -1..3 or 99
  if (a == 3 && b == 2) return -1; if (a == 2 && b == 2) return 0; if (a == 3 && b == 3) return 1; if (a == 2 && b == 3) return 2; if (a == 3 && b == 4) return 3; return 99;
}
static const int RLa[5] = {3, 2, 3, 2, 3}, RLb[5] = {2, 2, 3, 3, 4}; // index d+1
static const int CL[5] = {7, 6, 8, 7, 9};

struct Parse { vector<int> word; int d0; char tp; int zi; };
static bool parse_rect(Parse &P) {
  int i = (int)Lt.size() - 1;
  if (i < 0 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c != 1) return false; i--;
  if (i < 0 || Lt[i].sym != 0 || Lt[i].big || Lt[i].c != 1) return false; i--;
  static vector<uint64_t> ones; ones.clear();
  while (true) {
    if (i < 0 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c > 4) return false;
    ones.push_back(Lt[i].c); i--;
    if (i < 0 || Lt[i].sym != 0) return false;
    if (rgt(Lt[i], 1)) break;
    i--;
    if (ones.size() > 200000) return false;
  }
  size_t nb;
  if (ones.size() % 2 == 1) { if (ones.back() != 3) return false; P.tp = 'L'; nb = ones.size() - 1; }
  else {
    uint64_t a = ones[ones.size() - 2], b = ones[ones.size() - 1];
    if (a == 2 && b == 3) P.tp = '2'; else if (a == 3 && b == 3) P.tp = '1'; else return false;
    nb = ones.size() - 2;
  }
  if (nb == 0) return false;
  vector<int> dig; dig.reserve(nb / 2);
  for (size_t j = 0; j < nb; j += 2) { int d = ABd(ones[j], ones[j + 1]); if (d == 99) return false; dig.push_back(d); }
  P.d0 = dig[0]; P.word.assign(dig.rbegin(), dig.rend() - 1); // top first, excluding d0
  P.zi = i; return true;
}
static int Ed(uint64_t a, uint64_t b) { if (a==3&&b==2) return 0; if (a==4&&b==3) return 1; if (a==3&&b==3) return 2; if (a==4&&b==4) return 3; return 99; }
static const int ECL[4] = {7, 9, 8, 10};
static bool parse2(Parse &P) {
  int i = (int)Lt.size() - 1;
  if (i < 1 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c > 3 || Lt[i-1].sym != 0 || Lt[i-1].big || Lt[i-1].c != 1) return false;
  static vector<uint64_t> ones; ones.clear(); ones.push_back(Lt[i].c + 1); i -= 2;
  while (true) {
    if (i < 0 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c > 4) return false;
    ones.push_back(Lt[i].c); i--;
    if (i < 0 || Lt[i].sym != 0) return false;
    if (rgt(Lt[i], 1)) break;
    i--;
    if (ones.size() > 200000) return false;
  }
  size_t nb;
  if (ones.size() % 2 == 1) { if (ones.back() != 3) return false; P.tp = 'L'; nb = ones.size() - 1; }
  else {
    uint64_t a = ones[ones.size() - 2], b = ones[ones.size() - 1];
    if (a == 2 && b == 3) P.tp = '2'; else if (a == 3 && b == 3) P.tp = '1'; else return false;
    nb = ones.size() - 2;
  }
  if (nb == 0) return false;
  vector<int> dig; dig.reserve(nb / 2);
  for (size_t j = 0; j < nb; j += 2) { int d = j ? ABd(ones[j], ones[j + 1]) : Ed(ones[j], ones[j + 1]); if (d == 99) return false; dig.push_back(d); }
  P.d0 = dig[0]; P.word.assign(dig.rbegin(), dig.rend() - 1); // top first, excluding d0
  P.zi = i; return true;
}
static bool parse3(Parse &P) {
  int i = (int)Lt.size() - 1;
  if (i < 0 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c > 2) return false; i--;
  if (i < 0 || Lt[i].sym != 0 || Lt[i].big || Lt[i].c != 1) return false; i--;
  static vector<uint64_t> ones; ones.clear();
  while (true) {
    if (i < 0 || Lt[i].sym != 1 || Lt[i].big || Lt[i].c > 4) return false;
    ones.push_back(Lt[i].c); i--;
    if (i < 0 || Lt[i].sym != 0) return false;
    if (rgt(Lt[i], 1)) break;
    i--;
    if (ones.size() > 200000) return false;
  }
  size_t nb;
  if (ones.size() % 2 == 1) { if (ones.back() != 3) return false; P.tp = 'L'; nb = ones.size() - 1; }
  else {
    uint64_t a = ones[ones.size() - 2], b = ones[ones.size() - 1];
    if (a == 2 && b == 3) P.tp = '2'; else if (a == 3 && b == 3) P.tp = '1'; else return false;
    nb = ones.size() - 2;
  }
  if (nb == 0) return false;
  vector<int> dig; dig.reserve(nb / 2);
  for (size_t j = 0; j < nb; j += 2) { int d = ABd(ones[j], ones[j + 1]); if (d == 99) return false; dig.push_back(d); }
  P.d0 = dig[0]; P.word.assign(dig.rbegin(), dig.rend() - 1); // top first, excluding d0
  P.zi = i; return true;
}
static bool ok_scan(const vector<int> &w, size_t from, int lowc) {
  bool s = false;
  for (size_t j = from; j <= w.size(); j++) {
    int d = (j == w.size()) ? lowc : w[j];
    if (d == 2) continue;
    if (d == 3) { if (s) s = false; else return false; }
    else s = true;
  }
  return true;
}
static bool try_jump() {
  Parse P; if (!parse_rect(P)) return false;
  if (P.d0 == -1) return false;
  if (h != 0) return false;
  // zeros available from head (head cell is 0): z = 1 + R top zero run; infinite if R empty or only zeros
  bool zinf = false; Big z;
  if (Rt.empty()) zinf = true;
  else if (Rt.back().sym == 0) { if (Rt.size() == 1) zinf = true; else z = add(Big(1), cnt(Rt.back())); }
  else z = Big(1);
  int n = P.word.size();
  int lowc = (P.d0 == 2 || P.d0 == 3) ? 3 : P.d0;
  // prefix check for 3 in Q: first index of a 3
  int first3 = n; for (int j = 0; j < n; j++) if (P.word[j] == 3) { first3 = j; break; }
  for (int Lw = n; Lw >= 0; Lw--) {
    int qlen = n - Lw; if (qlen > first3) break; // Q must not contain 3; Q grows as Lw decreases
    if (!ok_scan(P.word, qlen, lowc)) continue;
    // k = (2*4^(Lw+1)-5)/3 - wv(ws+[d0])
    Big Pp(0), Nn(0); // wv = Pp - Nn
    // wv computed by Horner over ws + [d0]
    {
      Big acc; bool neg = false; // signed Horner using two accumulators
      Big pos(0), ngt(0);
      for (int j = qlen; j <= n; j++) {
        int d = (j == n) ? P.d0 : P.word[j];
        pos = mulsmall(pos, 4); ngt = mulsmall(ngt, 4);
        if (d > 0) pos = add(pos, Big(d)); else if (d < 0) ngt = add(ngt, Big(1));
      }
      Pp = pos; Nn = ngt; (void)acc; (void)neg;
    }
    Big num = sub(mulsmall(pow4(Lw + 1), 2), Big(5)); uint32_t rem; Big third = divsmall(num, 3, &rem);
    Big Tt = add(third, Nn);
    if (cmp(Tt, Pp) <= 0) continue;
    Big k = sub(Tt, Pp);
    Big twok = mulsmall(k, 2);
    if (!zinf && cmp(twok, z) > 0) continue;
    // N = sum cl(ws+[d0]) + 2k - (7Lw + 8)
    uint64_t cls = 0; for (int j = qlen; j <= n; j++) { int d = (j == n) ? P.d0 : P.word[j]; cls += CL[d + 1]; }
    Big Nb = add(Big(cls), twok); Nb = sub(Nb, Big(7ULL * Lw + 8));
    // rebuild L
    Big zl = sub(cnt(Lt[P.zi]), Big(2));
    Lt.resize(P.zi);
    pushB(Lt, 0, zl); pushB(Lt, 1, Nb); pushn(Lt, 0, 2);
    if (P.tp == 'L') pushn(Lt, 1, 3);
    else if (P.tp == '2') { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 2); }
    else { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 3); }
    vector<int> nw(P.word.begin(), P.word.begin() + qlen); for (int j = 0; j < Lw; j++) nw.push_back(2); nw.push_back(1);
    for (int d : nw) { pushn(Lt, 0, 1); pushn(Lt, 1, RLb[d + 1]); pushn(Lt, 0, 1); pushn(Lt, 1, RLa[d + 1]); }
    pushn(Lt, 0, 1); pushn(Lt, 1, 1);
    // consume 2k zeros from head
    Big rm = sub(twok, Big(1));
    if (!Rt.empty()) {
      if (Rt.back().sym == 0) { Big c = cnt(Rt.back()); Rt.pop_back(); Big left = sub(c, rm); if (!left.zero()) pushB(Rt, 0, left); }
      else { if (!rm.zero()) { fprintf(stderr, "jump zero mismatch\n"); exit(1); } }
    }
    h = pop1(Rt);
    jumps++;
    return true;
  }
  return false;
}

static bool try_jump3() {
  Parse P; if (!parse3(P)) return false;
  if (P.d0 == -1) return false;
  if (h != 1) return false; if (!Rt.empty() && Rt.back().sym != 0) return false; int f = Lt.back().c - 1;
  // zeros available from head (head cell is 0): z = 1 + R top zero run; infinite if R empty or only zeros
  bool zinf = false; Big z;
  if (Rt.empty()) zinf = true;
  else if (Rt.back().sym == 0) { if (Rt.size() == 1) zinf = true; else z = cnt(Rt.back()); }
  else z = Big(1);
  int n = P.word.size();
  int lowc = (P.d0 == 2 || P.d0 == 3 || P.d0 == 1 && f) ? 3 : P.d0;
  // prefix check for 3 in Q: first index of a 3
  int first3 = n; for (int j = 0; j < n; j++) if (P.word[j] == 3) { first3 = j; break; }
  for (int Lw = n; Lw >= 0; Lw--) {
    int qlen = n - Lw; if (qlen > first3) break; // Q must not contain 3; Q grows as Lw decreases
    if (!ok_scan(P.word, qlen, lowc)) continue;
    // k = (2*4^(Lw+1)-5)/3 - wv(ws+[d0])
    Big Pp(0), Nn(0); // wv = Pp - Nn
    // wv computed by Horner over ws + [d0]
    {
      Big acc; bool neg = false; // signed Horner using two accumulators
      Big pos(0), ngt(0);
      for (int j = qlen; j <= n; j++) {
        int d = (j == n) ? P.d0 : P.word[j];
        pos = mulsmall(pos, 4); ngt = mulsmall(ngt, 4);
        if (d > 0) pos = add(pos, Big(d)); else if (d < 0) ngt = add(ngt, Big(1));
      }
      Pp = pos; Nn = ngt; (void)acc; (void)neg;
    }
    Big num = sub(mulsmall(pow4(Lw + 1), 2), Big(5)); uint32_t rem; Big third = divsmall(num, 3, &rem);
    Big Tt = add(third, Nn);
    if (cmp(Tt, Pp) <= 0) continue;
    Big k = sub(Tt, Pp);
    k = sub(mulsmall(k, 2), Big(f)); if (k.zero()) continue; Big twok = mulsmall(k, 4);
    if (!zinf && cmp(twok, z) > 0) continue;
    // N = sum cl(ws+[d0]) + 2k - (7Lw + 8)
    uint64_t cls = 0; for (int j = qlen; j <= n; j++) { int d = (j == n) ? P.d0 : P.word[j]; cls += CL[d + 1]; }
    Big Nb = add(Big(cls + f), twok); Nb = sub(Nb, Big(7ULL * Lw + 8));
    // rebuild L
    Big zl = sub(cnt(Lt[P.zi]), Big(2));
    Lt.resize(P.zi);
    pushB(Lt, 0, zl); pushB(Lt, 1, Nb); pushn(Lt, 0, 2);
    if (P.tp == 'L') pushn(Lt, 1, 3);
    else if (P.tp == '2') { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 2); }
    else { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 3); }
    vector<int> nw(P.word.begin(), P.word.begin() + qlen); for (int j = 0; j < Lw; j++) nw.push_back(2); nw.push_back(1);
    for (int d : nw) { pushn(Lt, 0, 1); pushn(Lt, 1, RLb[d + 1]); pushn(Lt, 0, 1); pushn(Lt, 1, RLa[d + 1]); }
    pushn(Lt, 0, 1); pushn(Lt, 1, 1);
    // consume 2k zeros from head
    Big rm = twok;
    if (!Rt.empty()) {
      if (Rt.back().sym == 0) { Big c = cnt(Rt.back()); Rt.pop_back(); Big left = sub(c, rm); if (!left.zero()) pushB(Rt, 0, left); }
      else { if (!rm.zero()) { fprintf(stderr, "jump zero mismatch\n"); exit(1); } }
    }
    h = 1;
    jumps++;
    return true;
  }
  return false;
}

static bool try_jump2() {
  Parse P; if (!parse2(P)) return false;
  if (P.d0 == -1) return false;
  if (h != 1 || Rt.empty() && 0) return false; if (!Rt.empty() && Rt.back().sym != 0) return false;
  // zeros available from head (head cell is 0): z = 1 + R top zero run; infinite if R empty or only zeros
  bool zinf = false; Big z;
  if (Rt.empty()) zinf = true;
  else if (Rt.back().sym == 0) { if (Rt.size() == 1) zinf = true; else z = cnt(Rt.back()); }
  else z = Big(1);
  int n = P.word.size();
  int lowc = (P.d0 == 2 || P.d0 == 3) ? 3 : P.d0;
  // prefix check for 3 in Q: first index of a 3
  int first3 = n; for (int j = 0; j < n; j++) if (P.word[j] == 3) { first3 = j; break; }
  for (int Lw = n; Lw >= 0; Lw--) {
    int qlen = n - Lw; if (qlen > first3) break; // Q must not contain 3; Q grows as Lw decreases
    if (!ok_scan(P.word, qlen, lowc)) continue;
    // k = (2*4^(Lw+1)-5)/3 - wv(ws+[d0])
    Big Pp(0), Nn(0); // wv = Pp - Nn
    // wv computed by Horner over ws + [d0]
    {
      Big acc; bool neg = false; // signed Horner using two accumulators
      Big pos(0), ngt(0);
      for (int j = qlen; j <= n; j++) {
        int d = (j == n) ? P.d0 : P.word[j];
        pos = mulsmall(pos, 4); ngt = mulsmall(ngt, 4);
        if (d > 0) pos = add(pos, Big(d)); else if (d < 0) ngt = add(ngt, Big(1));
      }
      Pp = pos; Nn = ngt; (void)acc; (void)neg;
    }
    Big num = sub(mulsmall(pow4(Lw + 1), 2), Big(5)); uint32_t rem; Big third = divsmall(num, 3, &rem);
    Big Tt = add(third, Nn);
    if (cmp(Tt, Pp) <= 0) continue;
    Big k = sub(Tt, Pp);
    Big twok = mulsmall(k, 2);
    if (!zinf && cmp(twok, z) > 0) continue;
    // N = sum cl(ws+[d0]) + 2k - (7Lw + 8)
    uint64_t cls = 0; for (int j = qlen; j <= n; j++) { if (j == n) cls += ECL[P.d0]; else cls += CL[P.word[j] + 1]; }
    Big Nb = add(Big(cls), twok); Nb = sub(Nb, Big(7ULL * Lw + 9));
    // rebuild L
    Big zl = sub(cnt(Lt[P.zi]), Big(2));
    Lt.resize(P.zi);
    pushB(Lt, 0, zl); pushB(Lt, 1, Nb); pushn(Lt, 0, 2);
    if (P.tp == 'L') pushn(Lt, 1, 3);
    else if (P.tp == '2') { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 2); }
    else { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 3); }
    vector<int> nw(P.word.begin(), P.word.begin() + qlen); for (int j = 0; j < Lw; j++) nw.push_back(2); 
    for (int d : nw) { pushn(Lt, 0, 1); pushn(Lt, 1, RLb[d + 1]); pushn(Lt, 0, 1); pushn(Lt, 1, RLa[d + 1]); }
    pushn(Lt, 0, 1); pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 3);
    // consume 2k zeros from head
    Big rm = twok;
    if (!Rt.empty()) {
      if (Rt.back().sym == 0) { Big c = cnt(Rt.back()); Rt.pop_back(); Big left = sub(c, rm); if (!left.zero()) pushB(Rt, 0, left); }
      else { if (!rm.zero()) { fprintf(stderr, "jump zero mismatch\n"); exit(1); } }
    }
    h = 1;
    jumps++;
    return true;
  }
  return false;
}

static void print_side(const vector<Run> &S, bool rev, int maxr) {
  int n = S.size();
  for (int k = 0; k < n && k < maxr; k++) { const Run &r = rev ? S[n - 1 - k] : S[k]; Big c = cnt(r); printf(" %d^%s", r.sym, EXACT ? tostr(c).c_str() : fm(c).c_str()); }
  if (n > maxr) printf(" ...(%d runs)", n);
}

#include <map>
map<pair<int,int>,long> ev;
static int step1() {
  if (st == 3 && h == 0) { int g=0,m=-1; int j=Rt.size()-1; if (j>=0 && Rt[j].sym==0) { g=rgt(Rt[j],99)?99:Rt[j].c; j--; } if (j>=0) m=rgt(Rt[j],99)?99:Rt[j].c; ev[{g,m}]++; }
    if (T_h[st][h]) { return 0; }
    int w = T_w[st][h], d = T_d[st][h], nq = T_q[st][h];
    if (nq == st) {
      vector<Run> &src = d == 1 ? Rt : Lt; vector<Run> &dst = d == 1 ? Lt : Rt;
      if (!src.empty() && src.back().sym == h) {
        Run &t = src.back();
        if (!t.big && t.c < (1ULL << 61)) { uint64_t c = t.c + 1; src.pop_back(); pushn(dst, w, c); }
        else { Big c = add(Big(1), cnt(t)); src.pop_back(); pushB(dst, w, c); }
      } else if (src.empty() && h == 0) { printf("the head runs away to the right\n"); exit(1); }
      else pushn(dst, w, 1);
      h = pop1(src); return 1;
    }
    if (d == 1) { pushn(Lt, w, 1); h = pop1(Rt); } else { pushn(Rt, w, 1); h = pop1(Lt); }
    st = nq;
    return 1;
}

static bool same(const vector<Run>&a,const vector<Run>&b){ size_t i=0,j=0; if(!a.empty()&&a[0].sym==0)i=1; if(!b.empty()&&b[0].sym==0)j=1; if(a.size()-i!=b.size()-j)return false; for(;i<a.size();i++,j++)if(a[i].sym!=b[j].sym||cmp(cnt(a[i]),cnt(b[j])))return false; return true; }
static bool small(const vector<Run>&a,const vector<Run>&b){ Big x,y; for(auto&r:a)x=add(x,cnt(r)); for(auto&r:b)y=add(y,cnt(r)); return cmp(y,add(x,Big(9000)))<0; }
static uint64_t njump[4], nrep[4];
uint64_t nchk=0,jumps3=0,n3=0,jumps2=0;
static void replay(vector<Run> L0, vector<Run> R0, int h0, int s0) { // replay a jump step by step and compare
  vector<Run> L1=Lt,R1=Rt; int h1=h,s1=st; Lt=L0;Rt=R0;h=h0;st=s0;
  for(uint64_t k=0;k<40000000;k++){ if(!step1())exit(1); if(st==s1&&h==h1&&Lt.size()==L1.size()&&same(Lt,L1)&&same(Rt,R1)){nchk++;return;} }
  printf("MISMATCH at macro %llu state %c\n",(unsigned long long)macro,65+s0); for(int z=0;z<2;z++){ auto&S=z?L1:L0; for(size_t i=S.size()>140?S.size()-140:0;i<S.size();i++) if(S[i].sym) printf(rgt(S[i],9)?" %s ":"%s",tostr(cnt(S[i])).c_str()); puts(""); print_side(z?R1:R0,true,12); puts("");} exit(1);
}
#include <random>
static const char *TM3 = "1RB0LA_1RC---_0LD1RD_1RG0RE_0RF1RC_1LF0LA_1RE1RH_---0LF_1RE---";
static void load() { for (int q = 0; q < 9; q++) for (int b = 0; b < 2; b++) { const char *x = TM3 + q * 7 + b * 3; T_h[q][b] = x[0] == '-'; if (T_h[q][b]) continue;
  T_w[q][b] = x[0] - '0'; T_d[q][b] = x[1] == 'R' ? 1 : -1; T_q[q][b] = x[2] - 'A'; } }
// one jump or one move; false on a halt
static bool advance(uint64_t check) {
  int k = st == 2 && h == 0 ? 1 : st == 2 ? 3 : st == 3 && h == 1 ? 2 : 0;
  if (k) {
    int h0 = h, s0 = st; vector<Run> L0, R0; if (nchk < check) { L0 = Lt; R0 = Rt; }
    if (k == 1 ? try_jump() : k == 2 ? try_jump2() : try_jump3()) { njump[k]++; if (nchk < check && small(L0, Lt)) { replay(L0, R0, h0, s0); nrep[k]++; } return true; }
  }
  return step1();
}
static void events(const map<pair<int,int>,long> &m) { for (auto &e : m) if (e.first.first == 0) { if (e.first.second < 0) printf("  E on 0, blank tape ahead: %ld\n", e.second); else printf("  E on 0, then %d ones: %ld\n", e.first.second, e.second); } }
int main(int argc, char **argv) {
  if (argc < 3) return 1;
  load(); string mode = argv[1]; uint64_t MAXM = strtod(argv[2], 0);
  if (mode == "run" || mode == "check") {
    uint64_t N = mode == "check" ? atoi(argv[3]) : 0; st = 8; int best = 0; Big wide;
    for (macro = 0; macro < MAXM; macro++) {
      if (!advance(N)) { printf("HALT after %llu moves\n", (unsigned long long)macro); break; }
      Parse P; 
      if (macro % 4096 == 0) for (auto *S : {&Lt, &Rt}) for (auto &r : *S) if (cmp(cnt(r), wide) > 0) wide = cnt(r);
      if (st == 2 && h == 0 && parse_rect(P) && P.d0 == 1) { bool full = true; for (int d : P.word) if (d != 2) full = false; int n = P.word.size() + 1;
        if (full && n > best) { best = n; printf("move %llu: full counter of %d digits, wall %s, blocks right of it %zu\n", (unsigned long long)macro, n, P.zi ? fm(cnt(Lt[P.zi - 1])).c_str() : "0", Rt.size() / 2); } }
    }
    printf("%llu moves, longest run seen %s cells; jumps by phase %llu %llu %llu, replayed %llu %llu %llu, none wrong\n", (unsigned long long)macro, fm(wide).c_str(),
      (unsigned long long)njump[1], (unsigned long long)njump[2], (unsigned long long)njump[3], (unsigned long long)nrep[1], (unsigned long long)nrep[2], (unsigned long long)nrep[3]);
    events(ev); return 0;
  }
  if (mode == "restarts") {
    st = 8;
    for (macro = 0; macro < MAXM; macro++) {
      if (st == 2 && h == 0 && Lt.size() == 3 && Lt[2].c == 1 && Lt[1].c == 1 && !Lt[0].big && Lt[0].sym == 1 && Lt[0].c == 3) {
        printf("%llu:", (unsigned long long)macro); int n = Rt.size();
        for (int i = n - 1; i >= 0 && i >= n - 24; i--) printf(" %s%s", Rt[i].sym ? "^" : "", tostr(cnt(Rt[i])).c_str());
        printf(" (%d runs)\n", n); }
      if (!advance(0)) { printf("HALT after %llu moves\n", (unsigned long long)macro); return 0; }
    }
    events(ev); return 0;
  }
  if (mode == "stack") {
    int O1 = atoi(argv[3]), O2 = atoi(argv[4]), W = atoi(argv[5]), hits = 0, halts = 0;
    for (int o = O1; o <= O2; o++) {
      Lt.clear(); Rt.clear(); ev.clear(); st = 3; h = 0; pushn(Lt, 1, o); pushn(Lt, 0, 1);
      for (int b : {3, 2, 3, 2, 2, 2, 7, W, 2, 512, 2, 128, 2, 32, 2, 8, 2, 2, 2, 2}) { pushn(Lt, 0, 1); pushn(Lt, 1, b); }
      bool halt = false; for (macro = 0; macro < MAXM && !halt; macro++) halt = !advance(0);
      long three = ev.count({0, 3}) ? ev[{0, 3}] : 0; hits += three > 0; halts += halt;
      if (three || halt) printf("outermost block %d: E on 0 1 1 1 0 %ld times%s\n", o, three, halt ? ", HALT" : "");
    }
    printf("%d of %d lengths show E on 0 1 1 1 0, %d halt\n", hits, O2 - O1 + 1, halts); return 0;
  }
  if (mode == "tape") {
    st = 2; pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 1); for (int k = argc - 1; k >= 3; k--) pushn(Rt, k % 2 == 0, atoi(argv[k]));
    for (macro = 0; macro < MAXM; macro++) if (!advance(0)) { printf("HALT after %llu moves\n", (unsigned long long)macro); return 0; }
    printf("no halt in %llu moves\n", (unsigned long long)macro); return 0;
  }
  int T = atoi(argv[3]); mt19937 g(atoi(argv[4])); int kind = atoi(argv[5]); long H = 0, T3 = 0; map<pair<int,int>,long> all;
  for (int n = 0; n < T; n++) {
    Lt.clear(); Rt.clear(); ev.clear(); h = 0; st = 2; pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 1);  // 1 1 1 0 1 D> 0 ... , a restart
    vector<pair<int,int>> seg; int M = 1 + g() % (kind ? 6 : 5);
    for (int k = 0; k < M; k++) { int e = g() % (kind ? 5 : 8); seg.push_back({0, (int)((kind ? 1 : k ? 2 : 40) + g() % ((kind ? 4u : 8u) << e))}); seg.push_back({1, kind ? (int)(2 + g() % 12) : 6}); }
    for (int k = (int)seg.size() - 1; k >= 0; k--) pushn(Rt, seg[k].first, seg[k].second);
    bool halt = false; for (uint64_t m = 0; m < MAXM && !halt; m++) halt = !advance(0);
    H += halt; T3 += ev.count({0, 3}); for (auto &e : ev) all[e.first] += e.second;
  }
  printf("%d tapes, %ld halts, %ld with E on 0 1 1 1 0\n", T, H, T3); events(all);
}
