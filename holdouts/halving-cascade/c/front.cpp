/* front: 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC as a chain of walls, each a small automaton.
 *
 * At the start of a sweep the tape is  s0 (10)^N0 s1 (10)^N1 s2 ... sk  with the head in C one cell left of it; the s_i are short words of
 * cells ("clusters", mostly a single wall 1, 0 or 111), the N_i long blocks.  A cluster sees from its left only letters: the ray comes in state E or F.  It
 * answers every letter by sending the ray back to the left, and gives letters to its right.  So it is a transducer, news goes only to the
 * right, and a cluster can read the word of many sweeps at once as long as the block before it does not get short (below MINB pairs); if it does, the word is
 * halved, and at a single letter the two clusters are joined.  Eight letters are read at once by tables made on the fly.
 * The last cluster is the front: long periodic stretches (w)^n, crossed at once when the ray leaves w in the state it came in.
 * Everything is exact.   front check N [MACHINE START] | front run BITS (or SWEEPS) SECONDS STATEFILE [MACHINE START]
 * front slips SWEEPS SECONDS STATEFILE [MACHINE START] | front two CLASS K LIMIT [MACHINE START]
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using std::string; using std::vector;
typedef unsigned char u8; typedef long long ll;
enum { A_ = 0, C_ = 2, D = 3, E = 4, F = 5 };
static const char *TM = "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC"; static int START = A_;
static int WR[6][2], DR[6][2], NX[6][2];
static const int WB = 12, MINB = 8, HARD = 5, CUT = 26;
[[noreturn]] static void die(const char *m, const string &s) { printf("ERROR %s %s\n", m, s.substr(0, 3000).c_str()); fflush(stdout); exit(3); }

/* ---- tapes with runs: an item is a cell 0/1 or 2 + index of a run */
static vector<string> words; static std::unordered_map<string, int> wordid;
static int wid(const string &w) { auto it = wordid.find(w); if (it != wordid.end()) return it->second; int k = words.size(); words.push_back(w); wordid.emplace(w, k); return k; }
struct Item { int w; ll n; };              // w = -1, -2: the cell 0, 1; otherwise the run words[w]^n
static const int BK = 10, BLK = -1000000;    // w = BLK + bits: ten cells at once (only inside eval), leftmost cell in the high bit
static inline bool cell(const Item &i) { return i.w < 0 && i.w > -3; }
static inline Item mk(int b) { return Item{-1 - b, 1}; }
static inline int val(const Item &i) { return -1 - i.w; }
typedef vector<Item> Seq;
static Seq parse(const string &s) {
  Seq r; for (size_t i = 0; i < s.size();) { if (s[i] != '(') { r.push_back(mk(s[i] - '0')); i++; continue; }
    size_t j = s.find('*', i), e = s.find(')', i); r.push_back(Item{wid(s.substr(i + 1, j - i - 1)), atoll(s.c_str() + j + 1)}); i = e + 1; }
  return r;
}
static void text(const Seq &q, size_t a, size_t b, string &s) { char t[32];
  for (size_t i = a; i < b; i++) if (cell(q[i])) s += char('0' + val(q[i])); else { s += '('; s += words[q[i].w]; snprintf(t, 32, "*%lld)", q[i].n); s += t; } }
static const string cutword = [] { string t; for (int k = 0; k < CUT; k++) t += "10"; return t; }(); // a long run of 10 becomes a block, see cut
static bool primitive(const string &w) { return (w + w).find(w, 1) == w.size(); }
/* Normal form, left to right: a period is guessed from the last place where the same WIN cells stood; four repeats make a run;
 * a run is moved as far left as it goes.  Any choice made here is exact: only the way of writing the tape changes. */
static const int WIN = 24, KEEP = 1500;
static void compress(const Seq &in, Seq &out) {
  static vector<uint32_t> stamp(1 << 16, 0), last(1 << 16, 0); static uint32_t now = 0;
  out.clear(); size_t base = 0, mat = 0, tp = 0, ii = 0, per = 0, cnt = 0, wait = 0; uint32_t win = 0; bool run = false; vector<int> todo; now++;
  auto fresh = [&]() { base = out.size(); run = true; mat = 0; per = cnt = wait = 0; now++; };
  auto put = [&](int b) {
    out.push_back(mk(b)); size_t j = out.size() - 1, l = j - base; win = (win << 1 | b) & ((1u << WIN) - 1);
    if (run && mat == l) { const string &w = words[out[base - 1].w]; if (w[l] - '0' == b) { mat++; if (mat == w.size()) { out.resize(base); out[base - 1].n++; fresh(); return; } } }
    if (per) { if (out[j].w == out[j - per].w) cnt++; else per = 0; }
    if (l + 1 < (size_t)WIN) return;
    uint32_t h = (win * 2654435761u) >> 16;
    if (!per && stamp[h] == now && j >= wait) { size_t p = j - last[h]; bool ok = p >= 3; for (int k = 0; ok && k < WIN; k++) ok = j - k >= base + p && out[j - k].w == out[j - k - p].w; if (ok) per = p, cnt = WIN; }
    stamp[h] = now; last[h] = j;
    if (!per || cnt + (size_t)WIN < 3 * per) return;
    size_t s = j + 1 - cnt; while (s > base + per && out[s - 1].w == out[s - 1 - per].w) s--;
    cnt = j + 1 - s; if (cnt < 3 * per) return;
    s -= per; string w(per, '0'); for (size_t k = 0; k < per; k++) w[k] = '0' + val(out[s + k]);
    if (!primitive(w) || (per >= 2 * (size_t)CUT && (w + w).find(cutword) != string::npos)) { wait = j + per; per = 0; return; }
    size_t n = (j + 1 - s) / per, rest = (j + 1 - s) % per; out.resize(s); out.push_back(Item{wid(w), (ll)n}); fresh(); for (size_t k = 0; k < rest; k++) out.push_back(mk(w[k] - '0')); mat = rest;
  };
  for (;;) {
    if (tp < todo.size()) { put(todo[tp++]); continue; }
    todo.clear(); tp = 0; if (ii >= in.size()) break;
    Item it = in[ii++]; if (cell(it)) { put(val(it)); continue; }
    string w = words[it.w]; size_t p = w.size(), l = out.size() - base;
    if (run && mat == l) { const string &v = words[out[base - 1].w]; if (v.size() == p && v.substr(l) + v.substr(0, l) == w) { for (size_t k = base; k < out.size(); k++) todo.push_back(val(out[k])); out.resize(base); out[base - 1].n += it.n; fresh(); continue; } }
    size_t sh = 0; while (out.size() > base && val(out.back()) == w[(2 * p - 1 - sh % p) % p] - '0') { out.pop_back(); sh++; }
    size_t r = sh % p; it.n += sh / p; string v = w.substr(p - r) + w.substr(0, p - r); it.w = wid(v); for (size_t k = 0; k < r; k++) todo.push_back(v[k] - '0');
    out.push_back(it); fresh();
  }
}
/* the ray through w^m, coming in state st from the left (dir 1) or from the right (dir 0) */
struct Pass { int m = -1; int w = 0; int k = 1; }; // m = 0: no
static vector<Pass> passes;
static const Pass &pass(int st, int dir, int w) {
  size_t key = (size_t)w * 12 + st * 2 + dir; if (key >= passes.size()) passes.resize(2 * key + 12); if (passes[key].m >= 0) return passes[key];
  Pass r; r.m = 0; const string &u = words[w];
  for (int m = 1; m <= 4 && !r.m; m++) {
    string t; for (int i = 0; i < m; i++) t += u; int x = dir ? 0 : t.size() - 1, s = st, e = t.size(); long n = 0; bool ok = true;
    while (x >= 0 && x < e) { int b = t[x] - '0'; if (NX[s][b] < 0 || ++n > 100000) { ok = false; break; } t[x] = '0' + WR[s][b]; x += DR[s][b]; s = NX[s][b]; }
    if (!ok || (dir ? x < 0 : x >= e)) break;
    if (s == st) { size_t p = 1; while (e % p || t.substr(p) != t.substr(0, e - p)) p++; r.m = m; r.k = e / p; r.w = wid(t.substr(0, p)); }
  }
  return passes[key] = r;
}
/* the ray through ten cells: exit direction, state, cells; ok 0: halt or a loop */
struct Bk { short bits; u8 st, dir, ok; }; static Bk bk[1 << BK][6][2];
static void initbk() { for (int x0 = 0; x0 < 1 << BK; x0++) for (int s0 = 0; s0 < 6; s0++) for (int d = 0; d < 2; d++) { int t = x0, s = s0, x = d ? 0 : BK - 1; bool ok = true;
  for (int n = 0; x >= 0 && x < BK; n++) { int h = 1 << (BK - 1 - x), b = !!(t & h); if (NX[s][b] < 0 || n > 10000) { ok = false; break; } t = WR[s][b] ? t | h : t & ~h; x += DR[s][b]; s = NX[s][b]; }
  bk[x0][s0][d] = Bk{(short)t, (u8)s, (u8)(x >= BK), ok}; } }
/* the same with the cells y just behind the ray: y st> w^m  gives  z y st>, so y st> w^(mn) gives z^n y st> (mirrored for dir 0); -1: no */
static std::unordered_map<string, int> chains; static ll chained = 0;
static int chain(int st, int dir, int w, const string &y, int m) {
  char h[32]; snprintf(h, 32, "%d %d %d ", w, st * 2 + dir, m); string key = h + y; auto it = chains.find(key); if (it != chains.end()) return it->second;
  string u; for (int i = 0; i < m; i++) u += words[w]; string t = dir ? y + u : u + y; int e = t.size(), p = u.size(), x = dir ? (int)y.size() : p - 1, s = st, r = -1; long n = 0;
  while (x >= 0 && x < e) { int b = t[x] - '0'; if (NX[s][b] < 0 || ++n > 100000) { x = -5; break; } t[x] = '0' + WR[s][b]; x += DR[s][b]; s = NX[s][b]; }
  if (x == (dir ? e : -1) && s == st && t.substr(dir ? p : 0, y.size()) == y) r = wid(dir ? t.substr(0, p) : t.substr(y.size()));
  chains.emplace(key, r); return r;
}
struct Ev { string next; int cost = 0, dr = 0; vector<u8> out; bool halt = false; };
static ll evals = 0, moves = 0;
/* the letter q into the cells S; tail: blank beyond the end, otherwise blocks (10) */
static Seq L, R, T, O;
static void unblock(const Seq &a, Seq &b) { b.clear(); for (const Item &i : a) if (i.w < -2) { for (int k = BK; k-- > 0;) b.push_back(mk((i.w - BLK) >> k & 1)); } else b.push_back(i); }
static void eval(bool tail, const Seq &S, int q, Ev &r, Seq &res) {
  L.clear(); for (char c : string("10101")) L.push_back(mk(c - '0'));
  R.assign(S.rbegin(), S.rend()); if (!tail) { R.clear(); for (int i = 0; i < WB; i++) { R.push_back(mk(0)); R.push_back(mk(1)); } R.insert(R.end(), S.rbegin(), S.rend()); }
  int st = q ? E : F, dir = 1; r.out.clear(); r.halt = false; evals++; size_t big = 4 * S.size() + 4000, low = R.size(); // low: of R from here down nothing was touched
  auto pushr = [&](const string &w) { for (size_t i = w.size(); i-- > 0;) R.push_back(mk(w[i] - '0')); };
  auto pushl = [&](const string &w) { for (char c : w) L.push_back(mk(c - '0')); };
  auto one = [&](const Item &it) { int b = val(it); if (NX[st][b] < 0) { r.halt = true; return; } if (DR[st][b] > 0) { L.push_back(mk(WR[st][b])); dir = 1; } else { R.push_back(mk(WR[st][b])); dir = 0; } st = NX[st][b]; };
  for (ll n = 0;; n++) {
    if (n > 20000000000) die("long", "");
    Seq &X = dir ? R : L;
    if (X.empty()) {
      if (!dir) {
        // one of the nine turns left in A, which does what D does two steps later: A 0 -> 0 R B, B 0 -> 0 L D
        if (st == A_ && !strncmp(TM, "0RB1LD_0LD", 10)) { const Item &z = R.back(); if (z.w >= 0 ? words[z.w][0] == '0' : z.w >= -2 ? val(z) == 0 : !((z.w - BLK) >> (BK - 1) & 1)) st = D; }
        if (st != D) die("left exit", "");
        R.push_back(mk(1)); break; }
      if (tail) { for (int i = 0; i < BK; i++) R.push_back(mk(0)); continue; }
      if (st != E && st != F) die("right exit", "");
      r.out.push_back(st == E); if (r.out.size() > 100000) die("letters", "");
      for (int i = 0; i < 6; i++) { Item z = L.back(); L.pop_back(); if (z.w >= 0) die("run at the right end", ""); if (z.w < -2) { for (int k = BK; k-- > 1;) L.push_back(mk((z.w - BLK) >> k & 1)); } }
      L.push_back(mk(0)); pushr("01010"); st = D; dir = 0; continue;
    }
    Item it = X.back(); X.pop_back(); 
    if (it.w < 0) {
      if (it.w >= -2) { // a cell: with nine more a block
        size_t z = X.size(); bool ten = z >= (size_t)BK - 1; int bits = val(it) << (dir ? BK - 1 : 0);
        for (int k = 1; ten && k < BK; k++) { const Item &y = X[z - k]; if (!cell(y)) ten = false; else bits |= val(y) << (dir ? BK - 1 - k : k); }
        if (!ten || !bk[bits][st][dir].ok) { if (dir) low = std::min(low, R.size()); one(it); if (r.halt) { moves += n; return; } continue; }
        X.resize(z - (BK - 1)); it.w = BLK + bits; }
      if (dir) low = std::min(low, R.size());
      const Bk &e = bk[it.w - BLK][st][dir];
      if (!e.ok) { int bits = it.w - BLK; if (dir) { for (int k = 0; k < BK - 1; k++) X.push_back(mk(bits >> k & 1)); it = mk(bits >> (BK - 1) & 1); } else { for (int k = BK; k-- > 1;) X.push_back(mk(bits >> k & 1)); it = mk(bits & 1); } if (dir) low = std::min(low, R.size()); one(it); if (r.halt) { moves += n; return; } continue; }
      it.w = BLK + e.bits; st = e.st; dir = e.dir; if (dir) L.push_back(it); else R.push_back(it); continue;
    }
    if (dir) low = std::min(low, R.size());
    const Pass p = pass(st, dir, it.w);
    if (p.m && it.n >= p.m) { ll k = it.n / p.m; if (it.n % p.m) X.push_back(Item{it.w, it.n % p.m}); Seq &Y = dir ? L : R; if (!Y.empty() && Y.back().w == p.w) { Y.back().n += k * p.k; if (!dir) low = std::min(low, R.size() - 1); } else Y.push_back(Item{p.w, k * p.k}); continue; }
    if (it.n >= 4) { // with one, two or four words of the cells behind the ray known, and one or two copies at a time
      Seq &Y = dir ? L : R; int p = words[it.w].size(), z = -1, m = 1; string y, near; size_t k = Y.size(); // near: nearest cell first
      for (int c = 1; c <= 4 && z < 0; c *= 2) {
        while ((int)near.size() < c * p && k > 0 && Y[k - 1].w < 0) { const Item &a = Y[--k]; if (a.w >= -2) near += char('0' + val(a)); else for (int j = 0; j < BK; j++) near += char('0' + ((a.w - BLK) >> (dir ? j : BK - 1 - j) & 1)); }
        if ((int)near.size() < c * p) break;
        y = near.substr(0, c * p); if (dir) std::reverse(y.begin(), y.end());
        for (m = 1; m <= 2; m++) { z = chain(st, dir, it.w, y, m); if (z >= 0) break; } }
      if (z >= 0) {
        ll n = it.n / m; if (it.n % m) X.push_back(Item{it.w, it.n % m});
        Y.resize(k); if (!dir) low = std::min(low, k); for (size_t j = near.size(); j-- > y.size();) Y.push_back(mk(near[j] - '0'));
        string zz = words[z]; size_t q = 1; while (zz.size() % q || zz.substr(q) != zz.substr(0, zz.size() - q)) q++;
        Y.push_back(Item{wid(zz.substr(0, q)), n * (ll)(zz.size() / q)}); if (dir) pushl(y); else pushr(y); chained++; continue; } }
    if (it.n > 1) X.push_back(Item{it.w, it.n - 1});
    if (dir) pushr(words[it.w]); else pushl(words[it.w]);
    if (L.size() + R.size() > big) { unblock(L, T); compress(T, L); T.assign(R.rbegin(), R.rend()); unblock(T, O); compress(O, T); R.assign(T.rbegin(), T.rend()); big = std::max(big, 2 * (L.size() + R.size())); low = 0; }
  }
  // the touched part and what follows it, up to the first run, in normal form; the rest is in it already
  size_t keep = low; while (keep > 0 && R[keep - 1].w < 0) keep--; if (keep > 0) keep--; for (int k = 0; k < KEEP && keep > 0 && R[keep - 1].w < 0; k++) keep--;
  T.assign(R.rbegin(), R.rend() - keep); unblock(T, O); compress(O, T); for (size_t i = keep; i-- > 0;) T.push_back(R[i]);
  size_t a = 0, e = T.size(); auto is = [&](size_t i, int b) { return cell(T[i]) && val(T[i]) == b; };
  r.cost = 3; while (a + 2 <= e && is(a, 1) && is(a + 1, 0)) a += 2, r.cost--;
  r.dr = 0;
  if (tail) while (e > a && is(e - 1, 0)) e--;
  else { int w = 0; while (e >= a + 2 && is(e - 2, 1) && is(e - 1, 0)) e -= 2, w++; r.dr = w - WB; }
  res.assign(T.begin() + a, T.begin() + e);
}
static void eval(const string &name, int q, Ev &r) { Seq t; eval(false, parse(name), q, r, t); r.next.clear(); text(t, 0, t.size(), r.next); }

/* ---- the automata of the clusters in the middle */
static const int FO = 48;
struct Fast { u8 out[FO]; int next; short cost, dr; u8 nout, ok; };       // ok: 0 not known, 1, 2 halt, 3 many letters (see many)
struct Oct { uint32_t out; int next; signed char cost, mc, dr, md; u8 nout, ok; }; // eight letters; ok 2: one by one
static vector<string> name; static std::unordered_map<string, int> ids; static vector<Fast> fast; static size_t namebytes = 0; static vector<int> hot; static vector<vector<Oct>> oct;
static std::unordered_map<int, vector<u8>> many;
static int get(const string &s) { auto it = ids.find(s); if (it != ids.end()) return it->second; int k = name.size(); ids.emplace(s, k); name.push_back(s); namebytes += s.size(); fast.resize(8 * k + 8, Fast{}); hot.resize(4 * k + 4, 0); oct.resize(4 * k + 4); return k; }
static void visitleft(const string &str, Ev &r) { // the left end: one sweep
  string t = str; for (int i = 0; i < WB; i++) t += "10"; int st = C_, x = 0; r.out.clear(); r.halt = false; r.cost = 0; bool first = true;
  t = "0" + t; // the cell under the head
  for (long n = 0;; n++) { if (n > 5000000) die("long", str);
    if (x == (int)t.size()) { if (st != E && st != F) die("right exit", str); r.out.push_back(st == E); t.resize(t.size() - 6); x = t.size(); t += "001010"; st = D; }
    if (x < 0) { if (st == C_) break; t = "0" + t; x = 0; }
    int b = t[x] - '0'; if (NX[st][b] < 0) { r.halt = true; return; } t[x] = '0' + WR[st][b]; x += DR[st][b]; st = NX[st][b]; first = false; }
  (void)first; int w = 0; while (t.size() >= 2 && t.compare(t.size() - 2, 2, "10") == 0) t.resize(t.size() - 2), w++; r.dr = w - WB; r.next = t;
}
static Ev ev;
static void fill(int st, int l) { // state 4s + 2u + v; names of the left end begin with 'L'
  int s = st >> 2, u = st >> 1 & 1, v = st & 1; const string nm = name[s]; bool left = nm[0] == 'L';
  if (left) { visitleft(nm.substr(1), ev); ev.next = "L" + ev.next; } else eval(nm, l ^ v, ev);
  Fast f{}; if (ev.halt) f.ok = 2;
  else { for (u8 &b : ev.out) b ^= u; f.ok = 1; if (ev.out.size() > (size_t)FO) { f.ok = 3; many[2 * st + l] = ev.out; } else { for (size_t i = 0; i < ev.out.size(); i++) f.out[i] = ev.out[i]; f.nout = ev.out.size(); }
    f.next = 4 * get(ev.next) + 2 * (u ^ (ev.dr & 1)) + (v ^ (ev.cost & 1)); f.cost = ev.cost; f.dr = ev.dr; }
  fast[2 * st + l] = f;
}
struct Word { vector<uint64_t> a; ll n = 0; // letters packed, first in the low bit
  inline void clear() { a.clear(); n = 0; } inline int at(ll i) const { return a[i >> 6] >> (i & 63) & 1; }
  inline void put(int b) { if (!(n & 63)) a.push_back(0); a[n >> 6] |= (uint64_t)b << (n & 63); n++; } };
struct Res { ll cost = 0, mc = 0, dr = 0, md = 0; bool halt = false; ll at = 0; };
static void buildoct(int st) { vector<Oct> t(256);
  for (int x = 0; x < 256; x++) { Oct o{}; int s = st, c = 0, d = 0, n = 0; bool ok = true; uint64_t out = 0;
    for (int i = 0; i < 8 && ok; i++) { int l = x >> i & 1; if (!fast[2 * s + l].ok) { if (name[s >> 2].size() > 400) { ok = false; break; } fill(s, l); } const Fast &f = fast[2 * s + l]; if (f.ok != 1 || n + f.nout > 32) { ok = false; break; }
      for (int j = 0; j < f.nout; j++) out |= (uint64_t)f.out[j] << n++;
        c += f.cost; d += f.dr; if (abs(c) > 100 || abs(d) > 100) { ok = false; break; } o.mc = std::max<int>(o.mc, c); o.md = std::min<int>(o.md, d); s = f.next; }
    o.ok = ok ? 1 : 2; o.out = out; o.nout = n; o.next = s; o.cost = c; o.dr = d; t[x] = o; }
  oct[st] = std::move(t); }
static ll letters = 0;
static void feed(int &st0, const Word &w, ll from, ll to, Word &o, Res &r) { // from is a multiple of 8
  int st = st0; ll cost = 0, mc = 0, dr = 0, md = 0, i = from; letters += to - from;
  o.a.assign((to - from) / 16 + 8, 0); uint64_t acc = 0; int na = 0; size_t k = 0; const u8 *in = (const u8 *)w.a.data();
  auto room = [&]() { if (k + 4 > o.a.size()) o.a.resize(2 * o.a.size()); };
  while (i < to) {
    if (i + 8 <= to) { 
      const Oct *t = oct[st].empty() ? nullptr : oct[st].data();
      if (!t) { if (++hot[st] >= 200) { buildoct(st); t = oct[st].data(); } }
      if (t) { const Oct &e = t[in[i >> 3]]; if (__builtin_expect(e.ok == 1, 1)) {
        acc |= (uint64_t)e.out << na; int m = na + e.nout; if (m >= 64) { o.a[k++] = acc; acc = na ? (uint64_t)e.out >> (64 - na) : 0; m -= 64; if (__builtin_expect(k + 4 > o.a.size(), 0)) room(); } na = m;
        mc = std::max(mc, cost + e.mc); md = std::min(md, dr + e.md); cost += e.cost; dr += e.dr; st = e.next; i += 8; continue; } }
    }
    ll e = std::min(to, (i | 7) + 1);
    for (; i < e; i++) { int l = w.at(i); if (!fast[2 * st + l].ok) fill(st, l); const Fast &f = fast[2 * st + l];
      if (f.ok == 2) { r = Res{cost, mc, dr, md, true, i}; return; }
      const u8 *b = f.out; int nb = f.nout; if (f.ok == 3) { const auto &m = many[2 * st + l]; b = m.data(); nb = m.size(); }
      for (int j = 0; j < nb; j++) { acc |= (uint64_t)b[j] << na; if (++na == 64) { o.a[k++] = acc; acc = 0; na = 0; room(); } }
      cost += f.cost; dr += f.dr; mc = std::max(mc, cost); md = std::min(md, dr); st = f.next; }
  }
  o.a[k] = acc; o.n = 64 * (ll)k + na; o.a.resize(k + 1); st0 = st; r = Res{cost, mc, dr, md, false, 0};
}

/* ---- the chain */
static vector<int> C; static vector<ll> N; static Seq tailseq; static string tailtext_() { string s; text(tailseq, 0, tailseq.size(), s); return s; } // C[i] names; the last cluster is the tail, C.back() = -1
static ll sweeps = 0, joins = 0, splits = 0, visits = 0, tailmax = 0;
static string full(); static bool frontdone = false;
static ll frontcells() { ll n = 0; for (const Item &x : tailseq) n += x.w < 0 ? 1 : x.n * (ll)words[x.w].size(); return n; }
static string history; // one line at each power of two
/* how tidy a word of letters is: read as triples xxx or xxy (any order), a slip is a place where a triple begins with two different letters */
/* The words between the walls.  slips: a three (bbb, bba, ...) that begins with two different letters.  Between two tidy stretches of 12 or more letters
 * (bbbaaa...) the charge is counted, b as 1 and a as -1, modulo 3 (section 16 of the README): breaks counts the gaps between tidy stretches, charged those
 * whose charge is not 0.  tidy counts the letters in those stretches. */
struct Tidy {
  ll n = 0, slips = 0, breaks = 0, charged = 0, tidy = 0;
  int ph = 0, a = -1, len[6] = {0, 0, 0, 0, 0, 0}, c = 0, last = -1, lastc = 0;
  void put(int b) {
    static const int before[6] = {0, 1, 2, 0, 2, 1};   // the charge of the first i letters of bbbaaa, modulo 3
    if (ph == 0) a = b;
    else if (ph == 1 && b != a) { slips++; ph = 0; a = b; }
    ph = (ph + 1) % 3;
    c = (c + (b ? 1 : 2)) % 3;
    for (int s = 0; s < 6; s++) {
      int at = (n + s) % 6;
      if ((at < 3) != (b == 1)) { len[s] = 0; continue; }
      if (++len[s] < 12) continue;
      tidy += len[s] == 12 ? 12 : 1;
      int rel = (c - before[(at + 1) % 6] + 3) % 3;
      if (len[s] == 12 && last >= 0) { breaks++; charged += rel != lastc; }
      last = s; lastc = rel;
    }
    n++;
  }
};
static bool counting = false; static vector<Tidy> tidyness(5000);
static vector<Word> pool; static void need(size_t i) { if (pool.size() < i + 2) die("too many clusters", ""); }
[[noreturn]] static void haltfound(size_t i, const string &w) { printf("HALT during the stretch after sweep %lld, in cluster %zu: %s\n%s\n", sweeps, i, w.substr(0, 3000).c_str(), full().c_str()); fflush(stdout); if (const char *d = getenv("LR_CKPT")) if (FILE *f = fopen((string(d) + "/HALT").c_str(), "w")) { fprintf(f, "HALT after sweep %lld in cluster %zu\n%s\n", sweeps, i, full().c_str()); fclose(f); } exit(0); }
static string text(size_t i) { return C[i] < 0 ? tailtext_() : name[C[i]]; }
static void cut(size_t i) { // after cluster i has done its word: take long runs out, drop it if empty
  if (C[i] < 0) { if (!frontdone) return; frontdone = false; int k = 0; bool any = false; for (const Item &x : tailseq) { if (cell(x) && val(x) == ((k & 1) ? 0 : 1)) { if (++k >= 2 * CUT) { any = true; break; } } else k = cell(x) && val(x) == 1; } if (!any) return; }
  for (;;) { string s = text(i); bool left = i == 0, tail = C[i] < 0; size_t p = string::npos, e = 0;
    p = s.find(cutword); if (p != string::npos) { e = p; while (s.compare(e, 2, "10") == 0) e += 2; string l = s.substr(0, p), r = s.substr(e); if (left && l.empty()) die("left cut", s);
      C[i] = get(l); if (tail) { tailseq = parse(r); C.push_back(-1); frontdone = true; } else C.insert(C.begin() + i + 1, get(r)); N.insert(N.begin() + i, (ll)(e - p) / 2); cut(i + 1); continue; }
    if (!tail && s.empty()) { N[i - 1] += N[i]; N.erase(N.begin() + i); C.erase(C.begin() + i); }
    return; }
}
/* cluster i reads the letters from..to of w; avail: the least length of the block before it in that time (0: not to be checked again);
 * v: parity of that block, relative to the letters.  false: the block would get short, nothing is changed. */
static bool run(size_t i, const Word &w, ll from, ll to, ll avail, int &v) {
  if (from == to) return true;
  need(i);
  if (C[i] < 0) { // the front
    static Ev t; static Seq s, s2; s = tailseq; ll cost = 0, mc = 0; int vv = v;
    for (ll k = from; k < to; k++) { eval(true, s, w.at(k) ^ vv, t, s2); if (t.halt) { if (avail - mc >= MINB) haltfound(i, "the front"); return false; } s.swap(s2); cost += t.cost; mc = std::max(mc, cost); vv ^= t.cost & 1; if (avail - mc < MINB) return false; }
    visits += to - from; tailseq.swap(s); tailmax = std::max<ll>(tailmax, tailseq.size()); frontdone = true; v = vv; N[i - 1] -= cost; return true;
  }
  int st = 4 * C[i] + v; Res r; Word &o = pool[i]; feed(st, w, from, to, o, r);
  if (i > 0 && avail - r.mc < MINB) return false;
  if (r.halt) haltfound(i, name[C[i]]);
  // committed from here on: the block before cluster i is long enough for the whole word
  ll before = N[i]; int old = C[i], vn = before & 1; C[i] = st >> 2; N[i] += r.dr;
  if (run(i + 1, o, 0, o.n, before + r.md, vn)) { if (counting) for (ll k = from; k < to; k++) tidyness[i].put(w.at(k)); if (i > 0) N[i - 1] -= r.cost; v = st & 1; if (o.n) cut(i + 1); return true; }
  C[i] = old; N[i] = before; splits++;
  if (to - from == 1) { // join
    if (i == 0) die("join at the left end", full());
    if (N[i] > 400) die("long join", full());
    string s = text(i); for (ll k = 0; k < N[i]; k++) s += "10"; s += text(i + 1);
    if (C[i + 1] < 0) { tailseq = parse(s); frontdone = true; C.pop_back(); C[i] = -1; } else { C[i] = get(s); C.erase(C.begin() + i + 1); } N.erase(N.begin() + i); joins++;
    if (!run(i, w, from, to, avail, v)) { if (avail >= HARD + 3) die("after a join", full()); return false; }
    return true; }
  ll m = to - from <= 8 ? 0 : (from + to) / 2 / 8 * 8; if (m <= from) { // one by one, in words of their own
    for (ll k = from; k < to; k++) { Word x; x.put(w.at(k)); if (!run(i, x, 0, 1, avail + 1000, v)) die("part", full()); } return true; }
  if (!run(i, w, from, m, avail + 1000, v) || !run(i, w, m, to, avail + 1000, v)) die("half", full());
  return true;
}
static bool advance(ll T) { Word w; w.a.assign(T / 64 + 1, 0); w.n = T; int v = 0; if (!run(0, w, 0, T, 0, v)) die("advance", ""); sweeps += T; for (size_t i = 0; i < N.size(); i++) if (N[i] < HARD) die("short block", full()); return true; }
static string full() { string o; char b[40]; for (size_t i = 0; i < C.size(); i++) { o += text(i); if (i < N.size()) { snprintf(b, 40, "[%lld]", N[i]); o += b; } } return o; }
static void setfull(const string &s) { C.clear(); N.clear(); size_t p = 0; for (;;) { size_t a = s.find('[', p); if (a == string::npos) { tailseq = parse(s.substr(p)); C.push_back(-1); break; } C.push_back(get(s.substr(p, a - p))); N.push_back(atoll(s.c_str() + a + 1)); p = s.find(']', a) + 1; } }
static void gc() { if (name.size() < 200000 && words.size() < 200000 && namebytes < 200000000 && chains.size() < 300000) return; namebytes = 0; string s = full(); name.clear(); ids.clear(); fast.clear(); hot.clear(); oct.clear(); many.clear(); passes.clear(); chains.clear(); words.clear(); wordid.clear(); setfull(s); }
static string expand(const string &s) { string o; for (size_t i = 0; i < s.size();) { if (s[i] == '(') { size_t j = s.find('*', i), e = s.find(')', i); string w = s.substr(i + 1, j - i - 1); for (ll k = atoll(s.c_str() + j + 1); k-- > 0;) o += w; i = e + 1; } else if (s[i] == '[') { for (ll k = atoll(s.c_str() + i + 1); k-- > 0;) o += "10"; i = s.find(']', i) + 1; } else if (s[i] == 'L') i++; else o += s[i++]; } return o; }
/* the direct run: the tapes at the start of sweeps */
struct Direct { vector<u8> t; long x, lo, hi; int st = START; ll n = 0; Direct() : t(1 << 24, 0) { x = lo = hi = t.size() / 2; }
  string to(ll S) { while (n < S) { int b = t[x]; if (NX[st][b] < 0) die("direct halt", ""); t[x] = WR[st][b]; x += DR[st][b]; st = NX[st][b]; if (x > hi) hi = x; if (x < lo) { lo = x; if (st == C_) n++; } }
    string s; for (long i = x + 1; i <= hi; i++) s += '0' + t[i]; while (s.back() == '0') s.pop_back(); return s; } };
static void load(const string &s) { // the first long run of 10
  size_t p = s.find("10101010101010101010101010101010101010101010101010101010"); if (p == string::npos) die("load", s); size_t e = p; while (s.compare(e, 2, "10") == 0) e += 2;
  C = {get("L" + s.substr(0, p)), -1}; N = {(ll)(e - p) / 2}; tailseq = parse(s.substr(e)); frontdone = true; cut(1); }
int main(int c, char **v) {
  string cmd = c > 1 ? v[1] : ""; int mi = cmd == "check" ? 3 : 5;  // MACHINE START: the machine with its states named as in TM (mirrored if need be), and the state it starts in
  if (c > mi + 1) TM = v[mi], START = v[mi + 1][0] - 'A';
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) { const char *p = TM + 7 * s + 3 * b; WR[s][b] = p[0] - '0'; DR[s][b] = p[1] == 'R' ? 1 : -1; NX[s][b] = p[2] == '-' ? -1 : p[2] - 'A'; }
  initbk(); pool.resize(100000); const ll S0 = 1000;
  if (cmd == "check") { ll to = atoll(v[2]), cmp = 0; Direct d; load(d.to(S0)); sweeps = S0; srand(1);
    while (sweeps < to) { ll T = 1 + rand() % (1 + rand() % 2000); if (sweeps + T > to) T = to - sweeps; advance(T); cmp++; if (expand(full()) != d.to(sweeps)) { printf("MISMATCH at sweep %lld\n%s\n%s\n", sweeps, full().substr(0, 3000).c_str(), d.to(sweeps).substr(0, 3000).c_str()); return 1; } }
    printf("%lld tapes compared, all equal, last at sweep %lld; %zu clusters, %lld joins\n", cmp, sweeps, C.size(), joins); return 0; }
  if (cmd == "run") { int bits = atoi(v[2]); double sec = atof(v[3]); const char *file = v[4]; double t0 = time(0);
    if (FILE *f = fopen(file, "r")) { static char buf[1 << 26]; ll s; if (fscanf(f, "%lld %lld %lld ", &s, &joins, &visits) != 3 || fscanf(f, "%67108863s", buf) != 1) die("state file", ""); setfull(buf); sweeps = s; int ch; fgetc(f); while ((ch = fgetc(f)) != EOF) history += (char)ch; fclose(f); }
    else { Direct d; load(d.to(S0)); sweeps = S0; }
    auto save = [&]() { string t = string(file) + ".tmp"; FILE *f = fopen(t.c_str(), "w"); if (!f) die("cannot write", t); fprintf(f, "%lld %lld %lld %s\n%s", sweeps, joins, visits, full().c_str(), history.c_str()); fclose(f); rename(t.c_str(), file); };
    double last = t0; ll next = 1; while (next <= sweeps) next *= 2; clock_t c0 = clock();
    const ll goal = bits < 63 ? 1ll << bits : atoll(v[2]); while (sweeps < goal) { ll T = std::min<ll>(std::max<ll>(sweeps / 64, 64), 1 << 18); T = std::min(T, std::min(next, goal) - sweeps); advance(T); gc(); double now = time(0);
      if (now - last > 60) { save(); last = now; }
      if (sweeps >= next || now - t0 > sec) { ll cells = frontcells(); char ln[600]; snprintf(ln, 600, "sweep %lld = 2^%.2f: %zu clusters, %lld joins, %lld splits, %lld front visits, front %lld cells in %zu letters, %lld evals, %.2e letters, %zu states, %.0f s\n", sweeps, __builtin_log2(sweeps), C.size(), joins, splits, visits, cells, tailseq.size(), evals, (double)letters, name.size(), double(clock() - c0) / CLOCKS_PER_SEC); fputs(ln, stdout); if (sweeps >= next) history += ln; fflush(stdout); if (sweeps >= next) next *= 2; if (now - t0 > sec) break; } }
    save(); return 0; }
  if (cmd == "slips") { // slips SWEEPS SECONDS STATEFILE [MACHINE START]: read the state, go on to that sweep and count the slips of the words between the walls; the state file stays as it is
    ll s; static char buf[1 << 26]; FILE *f = fopen(v[4], "r"); if (!f || fscanf(f, "%lld %lld %lld ", &s, &joins, &visits) != 3 || fscanf(f, "%67108863s", buf) != 1) die("state file", ""); fclose(f); setfull(buf); sweeps = s; counting = true;
    ll to = atoll(v[2]); double t0 = time(0); while (sweeps < to && time(0) - t0 < atof(v[3])) advance(std::min<ll>(to - sweeps, 1 << 18)), gc();
    size_t big = C.size() - 1; for (size_t i = C.size() - 1; i-- > 3;) if (name[C[i]].size() > 4) big = i;
    printf("sweeps %lld to %lld; the first cluster of several walls is number %zu; slips/letters of the words that come to wall 20, 40, ...:", s, sweeps, big); for (size_t i = 20; i < big; i += 20) printf(" %lld/%lld", tidyness[i].slips, tidyness[i].n);
    printf("\nbreaks between tidy stretches/those with a charge/letters in tidy stretches:"); for (size_t i = 20; i < big; i += 20) printf(" %lld/%lld/%lld", tidyness[i].breaks, tidyness[i].charged, tidyness[i].tidy);
    printf("\nslips and to that cluster %lld/%lld\n", tidyness[big].slips, tidyness[big].n); return 0; }
  if (cmd == "two") { // two CLASS K LIMIT [MACHINE START]: two walls K pairs apart, every word of a class: is a halt reachable?
    // class 0: triples xxx in any order; 1: bbbaaa...; 3: every word; 4: triples xxy in any order; 5: bba aab ...
    int cl = atoi(v[2]), K = atoi(v[3]), lim = atoi(v[4]); const char *W[3] = {"1", "0", "111"}; vector<string> q; std::unordered_map<string, int> from; Ev r; ll out = 0;
    auto push = [&](const string &k, int f) { if (from.emplace(k, f).second) q.push_back(k); };
    for (auto x : W) for (auto y : W) { string t = x; for (int i = 0; i < K; i++) t += "10"; t += y; for (int k = 0; k < 12; k++) push(t + " " + char('0' + k % 2) + char('0' + k / 2 % 3) + char('0' + k / 6), -1); }
    for (size_t n = 0; n < q.size(); n++) { string k = q[n]; size_t e = k.find(' '); string t = k.substr(0, e); int V = k[e + 1] - '0', ph = k[e + 2] - '0', a = k[e + 3] - '0'; if (q.size() > 5000000) die("too many", "");
      for (int na = 0; na < 2; na++) { int l; if (cl == 3) l = na; else { if (ph == 0 ? (cl == 1 || cl == 5) && na == a : na != a) continue; l = na ^ ((cl == 4 || cl == 5) && ph == 2); }
        eval(t, l ^ V, r); if (r.halt) { int len = 1; string x = k; for (int i = n; from[q[i]] >= 0; i = from[q[i]]) len++, x = q[from[q[i]]]; printf("a halt after %d letters, from %s\n", len, x.substr(0, x.find(' ')).c_str()); return 1; }
        if ((int)r.next.size() > lim || r.next.empty()) { out++; continue; } push(r.next + " " + char('0' + (V ^ (r.cost & 1))) + char('0' + (ph + 1) % 3) + char('0' + na), n); } }
    printf("class %d, %d pairs apart: no halt; %zu situations, %lld moves leave no wall or more than LIMIT cells\n", cl, K, q.size(), out); return 0; }
  puts("usage: front check N [MACHINE] | front run BITS SECONDS STATEFILE [MACHINE]"); return 2;
}
