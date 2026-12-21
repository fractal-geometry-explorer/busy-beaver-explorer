// Decoupled-sides abstract checker for the macro system of
// 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF (port of /tmp/w/abs/absint.py + /tmp/w/cart/cart3.py).
// usage: cart B kL,kR gL,gR REPS grams.txt JL,JR LIMITPAIRS [check file]
#include <bits/stdc++.h>
using namespace std;
typedef uint8_t u8;
typedef vector<u8> Cells;
static int B, BS[2], KS[2], GS[2], REPS, JL, JR;
static const u8 DOLLAR = 0xFF;
// run code: u*16+c, u: 0=x 1=y 2=z ; c: 1..B exact, 14=E, 15=O
static inline int RU(u8 r) { return r >> 4; }
static inline int RC(u8 r) { return r & 15; }
static inline u8 MK(int u, int c) { return (u8)(u * 16 + c); }
static const int CE = 14, CO = 15;
static inline bool big(int c) { return c >= CE; }
static int cls(long c) { if (c <= B) return (int)c; return c % 2 == 0 ? CE : CO; }
static int par(int c) { return big(c) ? (c == CE ? 0 : 1) : (c & 1); }

struct Side { vector<u8> w; vector<u8> t; };
static string skey(const Side &s) { string k(s.w.begin(), s.w.end()); k.push_back((char)0xFE); k.append(s.t.begin(), s.t.end()); return k; }
static Side sfromkey(const string &k) { Side s; size_t p = k.find((char)0xFE); s.w.assign(k.begin(), k.begin() + p); s.t.assign(k.begin() + p + 1, k.end()); return s; }

// ---------------- grams ----------------
static unordered_set<string> GR;                       // side char + G runs
static unordered_map<string, vector<u8>> GRIDX;        // side char + G-1 runs -> deeper runs
static long newgrams = 0;
static bool FREEZE = false;
static void addgram(const string &g) {
  if (FREEZE) return;
  if (GR.insert(g).second) { GRIDX[g.substr(0, g.size() - 1)].push_back((u8)g.back()); newgrams++; }
}
// ---------------- concrete machine ----------------
struct NeedMore { int side; };
struct Stk { Cells c; bool open; int id; size_t minsz = SIZE_MAX; };   // back = top (next to head)
static inline int g(const Stk &S, int i) {
  if (i < (int)S.c.size()) return S.c[S.c.size() - 1 - i];
  if (S.open) throw NeedMore{S.id};
  return 0;
}
static inline int ones(const Stk &S, int i) { int n = 0; while (g(S, i + n) == 1) n++; return n; }
static bool blank(const Stk &S, int i) {
  int n = (int)S.c.size() - i;
  for (int j = 0; j < n; j++) if (S.c[j] == 1) return false;
  if (S.open) throw NeedMore{S.id};
  return true;
}
static void pop(Stk &S, int n) { for (int k = 0; k < n; k++) { if (!S.c.empty()) { S.c.pop_back(); if (S.c.size() < S.minsz) S.minsz = S.c.size(); } else if (S.open) throw NeedMore{S.id}; } }
static void push_out(Stk &S, const Cells &cells) { for (int i = (int)cells.size() - 1; i >= 0; i--) S.c.push_back(cells[i]); }
static bool matchD(const Stk &S, int i, int &n, int &ln) {
  int c = ones(S, i);
  if (c % 2 == 1 && g(S, i + c) == 0 && g(S, i + c + 1) == 0) { n = (c - 1) / 2; ln = c + 2; return true; }
  return false;
}
static bool matchS(const Stk &S, int i, int &n, int &ln) {
  if (g(S, i) != 1) return false;
  int k = 0;
  while (g(S, i + 1 + 2 * k) == 0 && g(S, i + 2 + 2 * k) == 1) k++;
  if (k >= 1) { n = k - 1; ln = 2 * k + 1; return true; }
  return false;
}
static Cells Dw(int n) { Cells r{1}; for (int i = 0; i < n; i++) { r.push_back(1); r.push_back(1); } r.push_back(0); r.push_back(0); return r; }
static Cells Sw(int n) { Cells r{1}; for (int i = 0; i < n + 1; i++) { r.push_back(0); r.push_back(1); } return r; }
static Cells rep(const Cells &w, int k) { Cells r; for (int i = 0; i < k; i++) r.insert(r.end(), w.begin(), w.end()); return r; }
static Cells cat(initializer_list<Cells> ws) { Cells r; for (auto &w : ws) r.insert(r.end(), w.begin(), w.end()); return r; }
// O(w1,...,wk): outward order wk ++ ... ++ w1
static Cells O(initializer_list<Cells> ws) { vector<Cells> v(ws); Cells r; for (int i = (int)v.size() - 1; i >= 0; i--) r.insert(r.end(), v[i].begin(), v[i].end()); return r; }

enum Rule { NONE, EMPTYR, BLANK, RIGHT, EVEN, PAIRED, COLLIDE, PAIRR, DEF0, DEF1, DEF2, DEFB0, DEFBS,
            LEFT, RESTART, OVF2, OVF1, FINISHP, COLLISION, TURNB, WALL0, WALL1, LEFTJ, TURNJ };
static const char *RN[] = {"none","emptyR","blank","right","even","paired","collide","pairR","defect0","defect1","defect2","defect_blank0","defect_blankS",
  "left","restart","overflow2","overflow1","finishP","collision","turnB","wall0","wall1","leftJ","turnJ"};
struct Found { Rule r = NONE; int a = 0, b = 0, c = 0, d = 0; };

static Found find(char md, const Stk &L, const Stk &R) {
  Found f; int n, ln;
  if (md == 'R') {
    if (blank(R, 0)) { f.r = EMPTYR; return f; }
    if (g(R, 0) == 0 && g(R, 1) == 0 && g(R, 2) == 0) { f.r = BLANK; return f; }
    if (matchD(R, 0, n, ln)) { f.r = RIGHT; f.a = n; f.b = ln; return f; }
    int c = ones(R, 0);
    if (c >= 2 && c % 2 == 0 && g(R, c) == 0 && g(R, c + 1) == 0) { f.r = EVEN; f.a = c / 2 - 1; f.b = c + 2; return f; }
    if (g(R, 0) == 1 && g(R, 1) == 0) {
      int k = 0;
      while (g(R, 2 * k) == 1 && g(R, 2 * k + 1) == 0 && !(g(R, 2 * k + 2) == 0)) k++;
      if (k >= 2 && k % 2 == 0) { if (matchD(R, 2 * k, n, ln)) { f.r = PAIRED; f.a = k / 2; f.b = n; f.c = ln; return f; } }
      int n1, ln1;
      if (matchD(R, 2, n1, ln1)) {
        int i = 2 + ln1; int n2, ln2; bool d2 = matchD(R, i, n2, ln2);
        if (n1 == 0 && d2 && n2 == 0) { f.r = COLLIDE; return f; }
        if (n1 >= 2 && d2 && n2 == n1) { f.r = PAIRR; f.a = n1 - 2; return f; }
        int c2 = ones(R, i);
        if (c2 % 2 == 1 && g(R, i + c2) == 0) {
          int m = (c2 - 1) / 2;
          if (n1 == 0) { f.r = DEF0; f.a = m; f.b = i + c2 + 1; return f; }
          if (n1 == 1) { f.r = DEF1; f.a = m; f.b = i + c2 + 1; return f; }
          f.r = DEF2; f.a = n1 - 2; f.b = m; f.c = i + c2 + 1; return f;
        }
        if (c2 == 0 && g(R, i) == 0 && g(R, i + 1) == 0) {
          if (n1 == 0) { f.r = DEFB0; f.a = i + 2; return f; }
          f.r = DEFBS; f.a = n1 - 1; f.b = i + 2; return f;
        }
      }
    }
    return f;
  }
  if (md == 'L') {
    if (matchS(L, 0, n, ln)) { f.r = LEFT; f.a = n; f.b = ln; return f; }
    int k = 0;
    while (g(L, 2 * k) == 1 && g(L, 2 * k + 1) == 0) k++;
    if (k >= 1) {
      if (g(L, 2 * k) == 1 && g(L, 2 * k + 1) == 1 && g(L, 2 * k + 2) == 1) { f.r = RESTART; f.a = k - 1; return f; }
      if (g(L, 2 * k) == 1 && g(L, 2 * k + 1) == 1 && blank(L, 2 * k + 2)) { f.r = OVF2; f.a = k - 1; return f; }
      if (g(L, 2 * k) == 1 && blank(L, 2 * k + 1)) { if (matchD(R, 0, n, ln)) { f.r = OVF1; f.a = k - 1; f.b = n; f.c = ln; return f; } }
      int v[5]; for (int i = 0; i < 5; i++) v[i] = g(L, 2 * k + i);
      if (v[0] == 0 && v[1] == 1 && v[2] == 1 && v[3] == 0 && v[4] == 1) { f.r = FINISHP; f.a = k - 1; return f; }
    }
    { int v[6]; for (int i = 0; i < 6; i++) v[i] = g(L, i);
      if (v[0] == 0 && v[1] == 0 && v[2] == 1 && v[3] == 1 && v[4] == 0 && v[5] == 1) { f.r = COLLISION; return f; } }
    if (g(L, 0) == 1 && g(L, 1) == 1) { if (matchD(R, 0, n, ln)) { f.r = TURNB; f.a = n; f.b = ln; return f; } }
    if (blank(L, 0)) {
      if (matchD(R, 0, n, ln)) { int c = ones(R, ln); if (c % 2 == 1 && g(R, ln + c) == 0) { f.r = WALL0; f.a = n; f.b = (c - 1) / 2; f.c = ln + c + 1; return f; } }
    }
    if (g(L, 0) == 1 && blank(L, 1)) { if (matchD(R, 0, n, ln)) { f.r = WALL1; f.a = n; f.b = ln; return f; } }
    return f;
  }
  // J
  if (matchS(L, 0, n, ln)) { f.r = LEFTJ; f.a = n; f.b = ln; return f; }
  int k = 0;
  while (g(L, 2 * k) == 1 && g(L, 2 * k + 1) == 0) k++;
  if (g(L, 2 * k) == 1 && g(L, 2 * k + 1) == 1 && g(L, 2 * k + 2) == 1) { f.r = TURNJ; f.a = k; return f; }
  return f;
}
static const Cells X10{1, 0}, X11{1, 1}, X1{1};
static char apply(char md, const Found &f, Stk &L, Stk &R) {
  switch (f.r) {
    case EMPTYR: case BLANK:
      if (f.r == BLANK) pop(R, 3);
      push_out(R, cat({Dw(0), Dw(0)})); md = 'L'; break;
    case RIGHT: pop(R, f.b); push_out(L, Sw(f.a)); break;
    case EVEN: pop(R, f.b); push_out(R, cat({Dw(1 + f.a), X10})); md = 'L'; break;
    case PAIRED: pop(R, 4 * f.a + f.c); push_out(L, O({Sw(0), rep({1, 1, 0, 1}, f.a), rep(X10, f.b)})); break;
    case COLLIDE: pop(R, 8); push_out(R, cat({Dw(2), X10})); md = 'J'; break;
    case PAIRR: { int n = f.a; pop(R, 2 + 2 * (2 * (n + 2) + 3));
      Cells PL = cat({rep(X10, n + 4), rep(X11, n), Sw(0), Sw(0)}); push_out(L, PL); push_out(R, X10); break; }
    case DEF0: pop(R, f.b); push_out(R, cat({Cells{1, 1, 1, 1}, Dw(f.a), X1})); md = 'J'; break;
    case DEF1: pop(R, f.b); push_out(R, cat({Dw(0), Dw(0), Dw(1 + f.a), X1})); md = 'L'; break;
    case DEF2: pop(R, f.c); push_out(L, O({Sw(0), Sw(0), rep(X11, f.a), rep(X10, 2 + f.b)})); push_out(R, X1); break;
    case DEFB0: pop(R, f.a); push_out(L, O({Sw(0), Cells{1, 0, 0, 1}})); break;
    case DEFBS: pop(R, f.b); push_out(L, O({Sw(0), Sw(0), X1, rep(X11, f.a), X10})); break;
    case LEFT: pop(L, f.b); push_out(R, Dw(f.a)); break;
    case RESTART: pop(L, 2 * (f.a + 1) + 3); push_out(L, rep(X10, 1 + f.a)); md = 'R'; break;
    case OVF2: L.c.clear(); push_out(L, O({rep(X11, 1 + f.a), rep(X10, 2)})); push_out(R, X1); md = 'R'; break;
    case OVF1: L.c.clear(); pop(R, f.c); push_out(L, O({rep(X11, f.a), rep(X10, f.b + 2)})); push_out(R, X10); md = 'R'; break;
    case FINISHP: pop(L, 2 * (f.a + 1) + 2 + 3); push_out(R, Dw(1 + f.a)); md = 'J'; break;
    case COLLISION: pop(L, 6); push_out(R, Cells{1, 1, 1, 1}); md = 'J'; break;
    case TURNB: pop(L, 2); pop(R, f.b); push_out(L, rep(X10, 1 + f.a)); md = 'R'; break;
    case LEFTJ: pop(L, f.b); push_out(R, Dw(1 + f.a)); md = 'L'; break;
    case WALL0: L.c.clear(); pop(R, f.c); push_out(L, O({X10, rep(X1, 2 * f.a + 2), rep(X10, f.b + 2)})); push_out(R, X1); break;
    case WALL1: L.c.clear(); pop(R, f.b); push_out(L, rep(X10, f.a + 3)); push_out(R, X10); break;
    case TURNJ: pop(L, 2 * f.a + 3); push_out(L, rep(X10, 1 + f.a)); md = 'R'; break;
    default: break;
  }
  if (!L.open) { size_t z = 0; while (z < L.c.size() && L.c[z] == 0) z++; L.c.erase(L.c.begin(), L.c.begin() + z); }
  if (!R.open) { size_t z = 0; while (z < R.c.size() && R.c[z] == 0) z++; R.c.erase(R.c.begin(), R.c.begin() + z); }
  return md;
}
// ---------------- abstraction ----------------
static vector<pair<int, long>> tokenize(const Cells &cells) {  // cells outward
  vector<pair<int, long>> out; size_t i = 0, n = cells.size();
  while (i < n) {
    int u;
    if (cells[i] == 1 && i + 1 < n && cells[i + 1] == 0) { u = 0; i += 2; }
    else if (cells[i] == 1) { u = 1; i += 1; }
    else { u = 2; i += 1; }
    if (!out.empty() && out.back().first == u) out.back().second++; else out.push_back({u, 1});
  }
  return out;
}
static vector<int> cadd(int a, int b) {
  if (!big(a) && !big(b)) return {cls(a + b)};
  return {(par(a) + par(b)) % 2 == 0 ? CE : CO};
}
static vector<int> csub1(int a) {
  if (!big(a)) return {a - 1};
  vector<int> r{a == CO ? CE : CO};
  if ((B + 1) % 2 == (a == CO ? 1 : 0)) r.push_back(B);
  return r;
}
static vector<pair<u8, vector<u8>>> tail_pops(const vector<u8> &t, int side) {
  vector<pair<u8, vector<u8>>> res;
  if (t[0] == DOLLAR) { res.push_back({DOLLAR, t}); return res; }
  string k(1, side ? 'R' : 'L'); k.append(t.begin(), t.end());
  auto it = GRIDX.find(k);
  if (it == GRIDX.end()) return res;
  for (u8 nx : it->second) { vector<u8> nt(t.begin() + 1, t.end()); nt.push_back(nx); res.push_back({t[0], nt}); }
  return res;
}
static vector<Side> canon(const vector<u8> &win, const vector<u8> &tail, int side) {
  B = BS[side];
  vector<Side> out; vector<Side> work{Side{win, tail}};
  while (!work.empty()) {
    Side s = work.back(); work.pop_back();
    if (s.w.empty() || s.t[0] == DOLLAR) { out.push_back(s); continue; }
    u8 a = s.w.back(), f = s.t[0];
    if (RU(a) == RU(f) || (RU(a) == 1 && RU(f) == 2)) {
      for (auto &pn : tail_pops(s.t, side)) {
        const vector<u8> &nt = pn.second;
        if (RU(a) == RU(f)) {
          for (int c : cadd(RC(a), RC(f))) { Side t2; t2.w.assign(s.w.begin(), s.w.end() - 1); t2.w.push_back(MK(RU(a), c)); t2.t = nt; work.push_back(t2); }
        } else {
          for (int c1 : csub1(RC(a))) for (int c2 : csub1(RC(f))) {
            vector<u8> w2(s.w.begin(), s.w.end() - 1);
            if (c1 != 0) w2.push_back(MK(1, c1));
            vector<u8> w3;
            if (!w2.empty() && RU(w2.back()) == 0) { w3.assign(w2.begin(), w2.end() - 1); w3.push_back(MK(0, cadd(RC(w2.back()), 1)[0])); }
            else { w3 = w2; w3.push_back(MK(0, 1)); }
            if (c2 != 0) w3.push_back(MK(2, c2));
            work.push_back(Side{w3, nt});
          }
        }
      }
      continue;
    }
    out.push_back(s);
  }
  return out;
}
static vector<Side> sides_from_cells(const Cells &cells, const vector<u8> &tail, int side) {
  B = BS[side];
  auto tk = tokenize(cells);
  vector<u8> runs; for (auto &p : tk) runs.push_back(MK(p.first, cls(p.second)));
  vector<Side> res;
  for (auto &s : canon(runs, tail, side)) {
    int K = KS[side];
    Side o; o.w.assign(s.w.begin(), s.w.begin() + min((int)s.w.size(), K));
    vector<u8> t = s.t;
    for (int i = (int)s.w.size() - 1; i >= K; i--) {
      string gk(1, side ? 'R' : 'L'); gk.push_back((char)s.w[i]); gk.append(t.begin(), t.end());
      addgram(gk);
      vector<u8> nt{s.w[i]}; nt.insert(nt.end(), t.begin(), t.end() - 1); t = nt;
    }
    o.t = t;
    static int FILL = getenv("FILL") ? atoi(getenv("FILL")) : 0;
    if (!FILL) { res.push_back(o); continue; }
    vector<Side> wk{o};
    while (!wk.empty()) {
      Side x = wk.back(); wk.pop_back();
      if ((int)x.w.size() >= K || x.t[0] == DOLLAR) { res.push_back(x); continue; }
      for (auto &pn : tail_pops(x.t, side)) { Side y = x; y.w.push_back(pn.first); y.t = pn.second; wk.push_back(y); }
    }
  }
  return res;
}
static long repval(int c, int ri) {
  if (!big(c)) return c;
  long base = ((B + 1) % 2 == (c == CE ? 0 : 1)) ? B + 1 : B + 2;
  return base + 2 * ri;
}
static const Cells UNIT[3] = {{1, 0}, {1}, {0}};
static Cells concretize(const vector<u8> &w, int ri) {
  Cells c; for (u8 r : w) { long k = repval(RC(r), ri); for (long i = 0; i < k; i++) c.insert(c.end(), UNIT[RU(r)].begin(), UNIT[RU(r)].end()); }
  return c;
}
struct Conf { char md; Side l, r; };
struct StuckInfo { string why; Conf c; };
static string runstr(u8 r) { if (r == DOLLAR) return "$"; string s(1, "xyz"[RU(r)]); int c = RC(r); s += c == CE ? "E" : c == CO ? "O" : to_string(c); return s; }
static string sidestr(const Side &s) { string o; for (u8 r : s.w) o += runstr(r) + " "; o += "|"; for (u8 r : s.t) o += " " + runstr(r); return o; }
static long stuck_total = 0;
static vector<StuckInfo> STUCKS;
// successors of (md, l, r); appends to out (md, Lside, Rside)
static void succ(char md, const Side &l0, const Side &r0, vector<tuple<char, Side, Side>> &out, bool &stuck) {
  struct W { Side l, r; };
  vector<W> work{W{l0, r0}};
  while (!work.empty()) {
    W wk = work.back(); work.pop_back();
    bool lclosed = wk.l.t[0] == DOLLAR, rclosed = wk.r.t[0] == DOLLAR;
    int need = -1;
    vector<tuple<char, Cells, Cells>> results;
    for (int ri = 0; ri < REPS && need < 0; ri++) {
      B = BS[0]; Cells Lc = concretize(wk.l.w, ri); B = BS[1];
      for (int rj = 0; rj < REPS; rj++) {
        Cells Rc = concretize(wk.r.w, rj);
        Stk L{Cells(Lc.rbegin(), Lc.rend()), !lclosed, 0}, R{Cells(Rc.rbegin(), Rc.rend()), !rclosed, 1};
        try {
          Found f = find(md, L, R);
          if (f.r == NONE) { stuck = true; stuck_total++; if (STUCKS.size() < 20) STUCKS.push_back({"nomatch", Conf{md, wk.l, wk.r}}); continue; }
          char m2 = apply(md, f, L, R);
          results.emplace_back(m2, Cells(L.c.rbegin(), L.c.rend()), Cells(R.c.rbegin(), R.c.rend()));
        } catch (NeedMore &e) { need = e.side; break; }
      }
    }
    if (need >= 0) {
      if (wk.l.w.size() + wk.r.w.size() > 40) { stuck = true; stuck_total++; if (STUCKS.size() < 20) STUCKS.push_back({"deep", Conf{md, wk.l, wk.r}}); continue; }
      Side &s = need == 0 ? wk.l : wk.r;
      for (auto &pn : tail_pops(s.t, need)) {
        W w2 = wk; Side &s2 = need == 0 ? w2.l : w2.r;
        if (pn.first == DOLLAR) s2.t.assign(GS[need] - 1, DOLLAR);
        else { s2.w.push_back(pn.first); s2.t = pn.second; }
        work.push_back(w2);
      }
      continue;
    }
    for (auto &res : results) {
      auto ls = sides_from_cells(get<1>(res), wk.l.t, 0);
      auto rs = sides_from_cells(get<2>(res), wk.r.t, 1);
      for (auto &a : ls) for (auto &b : rs) out.emplace_back(get<0>(res), a, b);
    }
  }
}
// ---------------- parsing ----------------
static u8 parserun(const string &s) {
  if (s == "$") return DOLLAR;
  int u = s[0] == 'x' ? 0 : s[0] == 'y' ? 1 : 2;
  string c = s.substr(1); int cc = c == "E" ? CE : c == "O" ? CO : stoi(c);
  return MK(u, cc);
}
static u8 recl(u8 r, int side) { if (r == DOLLAR) return r; int c = RC(r); if (!big(c) && c > BS[side]) c = (c % 2 == 0) ? CE : CO; return MK(RU(r), c); }
static Side parseside(istringstream &is, int side) {
  Side s; string tok;
  while (is >> tok && tok != "|") s.w.push_back(recl(parserun(tok), side));
  for (int i = 0; i < GS[side] - 1; i++) { is >> tok; s.t.push_back(recl(parserun(tok), side)); }
  return s;
}
// ---------------- grouped driver ----------------
// One-sided rules (all of mode R; most of modes L and J) are evaluated on one side alone, with the other side
// a "poison" open stack (touching it throws NeedMore). Their effect on the other side is a pushed word.
// For bucket k and push word v: outputs are A x B with A = results on the active side, B = (v pushed onto
// every side of the other kind in k). Rules that read both sides fall back to pairwise succ().
static string headL(const string &sk) { Side s = sfromkey(sk); return string(s.w.begin(), s.w.begin() + min((size_t)JL, s.w.size())); }
static string headR(const string &sk) { Side s = sfromkey(sk); return string(s.w.begin(), s.w.begin() + min((size_t)JR, s.w.size())); }
static deque<string> SIDES; static unordered_map<string, int> SID;
static int intern(const string &s) { auto it = SID.find(s); if (it != SID.end()) return it->second; int id = (int)SIDES.size(); SIDES.push_back(s); SID.emplace(s, id); return id; }
static inline const string &STR(int id) { return SIDES[id]; }
struct Bucket { vector<int> L, R; unordered_set<int> inL, inR; size_t pl = 0, pr = 0;
  unordered_map<string, int> gid; vector<int> groups; vector<int> fb; };
struct Group { char md2; int active; Cells push; int prep, popc; string bk; unordered_map<int,int> srcA;   // active: 0 = L-only rule (push onto R), 1 = R-only (push onto L)
  unordered_map<string, vector<int>> A, Bm; unordered_set<int> inA, inB; };
static unordered_map<string, Bucket> BK;
static deque<Group> GRP;
static deque<string> Q; static unordered_set<string> inQ;
static long nL = 0, nR = 0, ops = 0, fbpairs = 0;
static string bkey(char md, const string &hl, const string &hr) { string k(1, md); k += 'H'; k += hl; k.push_back((char)0xFD); k += hr; return k; }
static map<pair<string,int>, pair<string,int>> PARL; static string CURK; static int CURL = -1;
static void addLk(const string &k, int s, const string &pk = CURK, int pl = CURL) { Bucket &b = BK[k]; if (b.inL.insert(s).second) { PARL[{k, s}] = {pk, pl}; b.L.push_back(s); nL++; if (inQ.insert(k).second) Q.push_back(k); } }
static void addRk(const string &k, int s) { Bucket &b = BK[k]; if (b.inR.insert(s).second) { b.R.push_back(s); nR++; if (inQ.insert(k).second) Q.push_back(k); } }
static void add(char md, const Side &l, const Side &r) {
  string kl = skey(l), kr = skey(r); string k = bkey(md, headL(kl), headR(kr)); addLk(k, intern(kl)); addRk(k, intern(kr));
}
// group gets a new L-side a / R-side b (sides of the successor configs, mode g.md2)
static void gaddA(Group &g, int a) {
  if (!g.inA.insert(a).second) return;
  g.srcA[a] = CURL;
  string ha = headL(STR(a)); bool fresh = !g.A.count(ha); g.A[ha].push_back(a);
  for (auto &kv : g.Bm) { string k = bkey(g.md2, ha, kv.first); addLk(k, a, g.bk, g.srcA[a]); if (fresh) for (auto &b : kv.second) addRk(k, b); ops++; }
}
static void gaddB(Group &g, int b) {
  if (!g.inB.insert(b).second) return;
  string hb = headR(STR(b)); bool fresh = !g.Bm.count(hb); g.Bm[hb].push_back(b);
  for (auto &kv : g.A) { string k = bkey(g.md2, kv.first, hb); addRk(k, b); if (fresh) for (auto &a : kv.second) addLk(k, a, g.bk, g.srcA[a]); ops++; }
}
static bool STK = false;
static void report_stuck(const char *why, char md, const Side &l, const Side &r) {
  if (!STK) printf("STUCK %s at %c L=%s R=%s\n", why, md, sidestr(l).c_str(), sidestr(r).c_str());
  STK = true;
}
// evaluate one side alone. side=0: L active (modes L,J), side=1: R active (mode R).
// returns false if a rule needs the other side (fallback). Otherwise fills entries (md2, push, sides).
struct Entry { char md2; Cells push; vector<Side> sides; int prep, popc; };
static bool oneside(char md, const Side &s0, int side, vector<Entry> &ents, const vector<u8> &phead) {
  vector<Side> work{s0};
  while (!work.empty()) {
    Side s = work.back(); work.pop_back();
    bool closed = s.t[0] == DOLLAR; int need = -1;
    vector<tuple<char, Cells, Cells, int, int>> res;
    for (int ri = 0; ri < REPS && need < 0; ri++) for (int pj = 0; pj < REPS; pj++) {
      B = BS[side]; Cells c = concretize(s.w, ri);
      B = BS[1 - side]; Cells pc = concretize(phead, pj);
      Stk A{Cells(c.rbegin(), c.rend()), !closed, side}, P{Cells(pc.rbegin(), pc.rend()), true, 1 - side};
      Stk &L = side == 0 ? A : P; Stk &R = side == 0 ? P : A;
      try {
        Found f = find(md, L, R);
        if (f.r == NONE) { if (side == 0) report_stuck("nomatch", md, s, Side{{}, vector<u8>(GS[1] - 1, DOLLAR)}); else report_stuck("nomatch", md, Side{{}, vector<u8>(GS[0] - 1, DOLLAR)}, s); return true; }
        char m2 = apply(md, f, L, R);
        size_t ms = min(P.minsz, pc.size());
        res.emplace_back(m2, Cells(A.c.rbegin(), A.c.rend()), Cells(P.c.begin() + ms, P.c.end()) /* pushed cells, back = top */, pj, (int)(pc.size() - ms));
      } catch (NeedMore &e) { need = e.side; break; }
    }
    if (need == 1 - side) return false;
    if (need == side) {
      if (s.w.size() > 40) { report_stuck("deep", md, s, s); return true; }
      for (auto &pn : tail_pops(s.t, side)) {
        Side s2 = s;
        if (pn.first == DOLLAR) s2.t.assign(GS[side] - 1, DOLLAR); else { s2.w.push_back(pn.first); s2.t = pn.second; }
        work.push_back(s2);
      }
      continue;
    }
    for (auto &r : res) ents.push_back(Entry{get<0>(r), get<2>(r), sides_from_cells(get<1>(r), s.t, side), get<3>(r), get<4>(r)});
  }
  return true;
}
// push word (stack order, back = top) onto passive side s
static vector<Side> pushonto(const Cells &push, const Side &s, int side, int prep, int popc) {
  vector<Side> out; bool closed = s.t[0] == DOLLAR;
  for (int ri = prep; ri <= prep; ri++) {
    B = BS[side]; Cells c = concretize(s.w, ri);
    Cells st(c.rbegin(), c.rend()); if ((int)st.size() < popc) { fprintf(stderr, "popc bug\n"); exit(9); } st.resize(st.size() - popc); st.insert(st.end(), push.begin(), push.end());
    if (closed) { size_t z = 0; while (z < st.size() && st[z] == 0) z++; st.erase(st.begin(), st.begin() + z); }
    for (auto &x : sides_from_cells(Cells(st.rbegin(), st.rend()), s.t, side)) out.push_back(x);
  }
  return out;
}
static int getgroup(Bucket &b, const string &k, char md2, int active, const Cells &push, int prep, int popc, bool &fresh) {
  string gk(1, md2); gk.push_back((char)active); gk.push_back((char)prep); gk += to_string(popc); gk.push_back(':'); gk.append(push.begin(), push.end());
  auto it = b.gid.find(gk); if (it != b.gid.end()) { fresh = false; return it->second; }
  GRP.push_back(Group{md2, active, push, prep, popc, k, {}, {}, {}, {}, {}}); int id = (int)GRP.size() - 1; b.gid[gk] = id; b.groups.push_back(id); fresh = true; return id;
}
static void passive_into(Group &g, int sk) {   // push g.push onto a passive side, add to g
  int ps = 1 - g.active; Side s = sfromkey(STR(sk));
  for (auto &x : pushonto(g.push, s, ps, g.prep, g.popc)) { int xk = intern(skey(x)); if (ps == 0) gaddA(g, xk); else gaddB(g, xk); }
}
static void pairwise(char md, int lk, int rk) {
  Side l = sfromkey(STR(lk)), r = sfromkey(STR(rk));
  vector<tuple<char, Side, Side>> out; bool st = false; succ(md, l, r, out, st); fbpairs++;
  if (st) { report_stuck("pairwise", md, l, r); for (auto &s : STUCKS) printf("  %s %c L=%s R=%s\n", s.why.c_str(), s.c.md, sidestr(s.c.l).c_str(), sidestr(s.c.r).c_str()); }
  for (auto &o : out) add(get<0>(o), get<1>(o), get<2>(o));
}
static void process(const string &k) {
  char md = k[0]; int act = md == 'R' ? 1 : 0;
  Bucket *bp = &BK[k];
  size_t nl = bp->L.size(), nr = bp->R.size(), pl = bp->pl, pr = bp->pr; bp->pl = nl; bp->pr = nr;
  vector<int> &PAS = act == 0 ? bp->R : bp->L;
  size_t na = act == 0 ? nl : nr, pa = act == 0 ? pl : pr, np = act == 0 ? nr : nl, pp = act == 0 ? pr : pl;
  // 1. new passive sides against existing groups and fallback actives
  for (size_t j = pp; j < np; j++) {
    int pk = PAS[j]; CURK = k; if (act == 1) CURL = pk;
    for (size_t gi = 0; gi < BK[k].groups.size(); gi++) passive_into(GRP[BK[k].groups[gi]], pk);
    for (size_t fi = 0; fi < BK[k].fb.size(); fi++) { int a = BK[k].fb[fi]; CURK = k; CURL = act == 0 ? a : pk; if (act == 0) pairwise(md, a, pk); else pairwise(md, pk, a); }
  }
  // 2. new active sides
  for (size_t i = pa; i < na; i++) {
    int ak = (act == 0 ? BK[k].L : BK[k].R)[i]; CURK = k; if (act == 0) CURL = ak;
    vector<Entry> ents;
    string hh = k.substr(2); size_t sep = hh.find((char)0xFD); string ph = act == 0 ? hh.substr(sep + 1) : hh.substr(0, sep);
    vector<u8> phead(ph.begin(), ph.end());
    if (!oneside(md, sfromkey(STR(ak)), act, ents, phead)) {
      BK[k].fb.push_back(ak);
      size_t npas = (act == 0 ? BK[k].R : BK[k].L).size();
      for (size_t j = 0; j < npas; j++) { int pk = (act == 0 ? BK[k].R : BK[k].L)[j]; CURL = act == 0 ? ak : pk; if (act == 0) pairwise(md, ak, pk); else pairwise(md, pk, ak); }
      continue;
    }
    for (auto &e : ents) {
      bool fresh; int id = getgroup(BK[k], k, e.md2, act, e.push, e.prep, e.popc, fresh);
      Group &g = GRP[id];
      for (auto &s : e.sides) { int sk = intern(skey(s)); if (act == 0) gaddA(g, sk); else gaddB(g, sk); }
      if (fresh) { size_t npas = (act == 0 ? BK[k].R : BK[k].L).size(); for (size_t j = 0; j < npas; j++) { int pj = (act == 0 ? BK[k].R : BK[k].L)[j]; if (act == 1) CURL = pj; passive_into(GRP[id], pj); } if (act == 1) CURL = -1; }
    }
  }
}
int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage\n"); return 1; }
  B = atoi(argv[1]); BS[1] = B; BS[0] = getenv("BL") ? atoi(getenv("BL")) : B;
  sscanf(argv[2], "%d,%d", &KS[0], &KS[1]); sscanf(argv[3], "%d,%d", &GS[0], &GS[1]);
  REPS = atoi(argv[4]); sscanf(argv[6], "%d,%d", &JL, &JR); long LIM = atol(argv[7]);
  ifstream in(argv[5]); string line; Conf start;
  while (getline(in, line)) {
    istringstream is(line); string t; is >> t;
    if (t == "START") { string m; is >> m; start.md = m[0]; start.l = parseside(is, 0); start.r = parseside(is, 1); }
    else if (t == "G") { string sd; is >> sd; int side = sd == "R"; string gk(1, sd[0]); string tok; while (is >> tok) gk.push_back((char)recl(parserun(tok), side)); addgram(gk); }
  }
  FREEZE = getenv("FREEZE") != nullptr;
  if (getenv("LEARN")) {   // LEARN=cfgfile ; argv[7] = steps ; sample every STRIDE
    ifstream cf(getenv("LEARN")); string tag, m, ls, rs; cf >> tag >> m >> ls >> rs;
    Stk L{Cells(), false, 0}, R{Cells(), false, 1};
    for (int i = (int)ls.size() - 1; i >= 0; i--) L.c.push_back(ls[i] - '0');
    for (int i = (int)rs.size() - 1; i >= 0; i--) R.c.push_back(rs[i] - '0');
    char md = m[0]; long N = LIM, stride = getenv("STRIDE") ? atol(getenv("STRIDE")) : 1000;
    unordered_set<string> G2; long next = 1;
    for (long it = 0; it < N; it++) {
      Found f = find(md, L, R);
      if (f.r == NONE) { printf("real run left macro mode at step %ld\n", it); break; }
      md = apply(md, f, L, R);
      if (it % stride == 0) {
        for (int side = 0; side < 2; side++) {
          Stk &S = side ? R : L; B = BS[side];
          auto tk = tokenize(Cells(S.c.rbegin(), S.c.rend()));
          vector<u8> runs; for (auto &p : tk) runs.push_back(MK(p.first, cls(p.second)));
          for (int i = 0; i < GS[side] - 1; i++) runs.push_back(DOLLAR);
          for (size_t i = 0; i + GS[side] <= runs.size(); i++) { string gk(1, side ? 'R' : 'L'); gk.append(runs.begin() + i, runs.begin() + i + GS[side]); G2.insert(gk); }
        }
      }
      if (it + 1 == next) { printf("step %ld grams %zu  Lcells %zu Rcells %zu\n", it + 1, G2.size(), L.c.size(), R.c.size()); fflush(stdout); next *= 2; }
    }
    FILE *fo = fopen(getenv("GOUT"), "w");
    for (auto &gk : G2) { fprintf(fo, "G %c", gk[0]); for (size_t i = 1; i < gk.size(); i++) fprintf(fo, " %s", runstr((u8)gk[i]).c_str()); fprintf(fo, "\n"); }
    fclose(fo); return 0;
  }
  fprintf(stderr, "grams %zu start %c L=%s R=%s\n", GR.size(), start.md, sidestr(start.l).c_str(), sidestr(start.r).c_str());
  int pass = 0; long steps = 0; auto t0 = chrono::steady_clock::now();
  add(start.md, start.l, start.r);
  while (true) {
    pass++; long g_at_start = newgrams;
    while (!Q.empty()) {
      string k = Q.front(); Q.pop_front(); inQ.erase(k);
      process(k); steps++;
      if (STK) { printf("stopping on stuck shape; L history (newest first):\n");
        pair<string,int> x = {CURK, CURL};
        for (int d = 0; d < 60 && x.second >= 0; d++) {
          string hh = x.first.substr(2); size_t sep = hh.find((char)0xFD); string hr = hh.substr(sep + 1);
          string rh; for (char c : hr) rh += runstr((u8)c) + " ";
          printf("  %c L=%s   Rhead=%s\n", x.first[0], sidestr(sfromkey(STR(x.second))).c_str(), rh.c_str());
          auto it = PARL.find(x); if (it == PARL.end()) break; x = it->second; }
        return 2; }
      static double lastp = 0; double nowp = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
      if (nowp - lastp > 30) { lastp = nowp; long ga = 0, gb = 0; for (auto &g : GRP) { ga += g.inA.size(); gb += g.inB.size(); } printf("  groupsizes A %ld B %ld\n", ga, gb);
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("steps %ld keys %zu groups %zu L %ld R %ld grams %zu queue %zu ops %ld fbpairs %ld %.0fs\n", steps, BK.size(), GRP.size(), nL, nR, GR.size(), Q.size(), ops, fbpairs, el); fflush(stdout);
      }
      if (nL + nR >= LIM) { printf("LIMIT\n");
        // sample processed pairs, check pairwise successors are present
        mt19937 rng(7); vector<string> ks; for (auto &kv : BK) if (kv.second.pl && kv.second.pr) ks.push_back(kv.first);
        long chk = 0, miss = 0;
        for (int it = 0; it < 20000 && !ks.empty(); it++) {
          Bucket &b = BK[ks[rng() % ks.size()]]; char md = ks[0][0];
          string kk; for (auto &kv : BK) if (&kv.second == &b) { kk = kv.first; break; }
          md = kk[0];
          Side l = sfromkey(STR(b.L[rng() % b.pl])), r = sfromkey(STR(b.R[rng() % b.pr]));
          vector<tuple<char, Side, Side>> out; bool st = false; succ(md, l, r, out, st);
          for (auto &o : out) { chk++; string kl = skey(get<1>(o)), kr = skey(get<2>(o)); string k2 = bkey(get<0>(o), headL(kl), headR(kr));
            auto f = BK.find(k2); int il = SID.count(kl) ? SID[kl] : -1, ir = SID.count(kr) ? SID[kr] : -1; if (f == BK.end() || !f->second.inL.count(il) || !f->second.inR.count(ir)) { miss++; if (miss < 5) printf("MISS %c L=%s R=%s -> %c L'=%s R'=%s  bucket %d inL %d inR %d\n", md, sidestr(l).c_str(), sidestr(r).c_str(), get<0>(o), sidestr(get<1>(o)).c_str(), sidestr(get<2>(o)).c_str(), f!=BK.end(), f!=BK.end() && (int)f->second.inL.count(il), f!=BK.end() && (int)f->second.inR.count(ir)); } }
        }
        printf("verify sample: %ld outputs, %ld missing; grams %zu newgrams %ld\n", chk, miss, GR.size(), newgrams); return 3; }
    }
    printf("pass %d done: keys %zu L %ld R %ld grams %zu (new this pass %ld)\n", pass, BK.size(), nL, nR, GR.size(), newgrams - g_at_start); fflush(stdout);
    if (newgrams == g_at_start) break;
    GRP.clear();
    for (auto &kv : BK) { kv.second.pl = 0; kv.second.pr = 0; kv.second.gid.clear(); kv.second.groups.clear(); kv.second.fb.clear(); if (inQ.insert(kv.first).second) Q.push_back(kv.first); }
  }
  printf("CLOSED keys %zu L %ld R %ld grams %zu\n", BK.size(), nL, nR, GR.size());
  // dump the invariant
  FILE *fo = fopen(getenv("OUT") ? getenv("OUT") : "invariant.txt", "w");
  for (auto &kv : BK) { fprintf(fo, "K %c\n", kv.first[0]); for (auto &l : kv.second.L) fprintf(fo, "L %s\n", sidestr(sfromkey(STR(l))).c_str()); for (auto &r : kv.second.R) fprintf(fo, "R %s\n", sidestr(sfromkey(STR(r))).c_str()); }
  fclose(fo);
  return 0;
}
