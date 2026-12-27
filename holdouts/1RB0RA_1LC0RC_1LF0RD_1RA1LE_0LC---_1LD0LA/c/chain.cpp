/* chain: 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA as a chain of small automata, whole stretches of sweeps at once.
 *
 * At the start of a sweep the tape is  011^N0 s1 011^N1 s2 011^N2 ... sk  and the head stands in D on its first cell.  The s_i are short
 * words of cells ("clusters"), the N_i long blocks.  A long block shields what is left of it (Lean: `shield`): a cluster sees
 * from its left only the states A or D in which the head arrives, and gives from its right side only such letters.  So cluster i is a
 * finite automaton that reads a word of letters and writes one; its transitions are found by running the machine cell by cell on a window.
 * The input of T sweeps is a power, and every automaton turns a word P U^n R into one of the same form, so T sweeps cost one
 * pass over the chain, whatever T is.  T is chosen so that no long block falls below MINB; at small blocks clusters are joined, long runs
 * inside a cluster are cut out.  Everything is exact.
 */
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <unordered_map>
#include <vector>
using std::string; using std::vector;
typedef unsigned char u8;
static const char *TM = "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA";
static int WR[6][2], DR[6][2], NX[6][2];
enum { A = 0, D = 3 };
static const int WB = 10;            // blocks of a neighbour kept in a window (even)
static const int MINB = 6, CUT = 26; // join below MINB, cut runs of CUT or more
enum Kind { LEFT, MID, TAIL };
struct Tr { int next = -1; int cost = 0, dr = 0; short nout = 0; bool halt = false; bool known = false; unsigned long long out = 0; };
struct Aut { vector<string> name; std::unordered_map<string, int> id; vector<Tr> tr; // tr[2*s+q]
  int get(const string &s) { auto it = id.find(s); if (it != id.end()) return it->second; int k = name.size(); id.emplace(s, k); name.push_back(s); tr.resize(2 * k + 2); return k; } };
static Aut aut[3];
static long tickets = 0;
[[noreturn]] static void die(const char *m, const string &s) { printf("ERROR %s %s\n", m, s.c_str()); exit(3); }
static void visit(Kind k, int s, int q) {
  string t; const string str = aut[k].name[s]; int x;
  if (k != LEFT) for (int i = 0; i < WB; i++) t += "100";
  x = t.size(); t += str;
  if (k != TAIL) for (int i = 0; i < WB; i++) t += "011";
  int st = q ? D : A; Tr r; r.known = true; const int M = 3 * WB; string res; size_t p = 0;
  for (long n = 0;; n++) {
    if (n > 5000000) die("long", str);
    if (k == TAIL && x + 2 >= (int)t.size()) t += "00";
    if (k != TAIL && x == (int)t.size()) {
      if (st != A && st != D) die("right exit", str);
      if (r.nout >= 60) die("many letters", str);
      if (st == D) r.out |= 1ull << r.nout; r.nout++;
      t.resize(t.size() - 6); x = t.size(); t += "11011011"; st = D;
    }
    if (k != LEFT && x == M - 6) {
      if ((st != D && st != 5) || t[x] != '1' || t[x + 1] != '1') { printf("st %d q %d t %s x %d\n", st, q, t.c_str(), x); die("left exit", str); }
      p = x + 2; r.cost = 2; while (t.compare(p, 3, "011") == 0) p += 3, r.cost--;
      break;
    }
    if (k == LEFT && x < 0) { t = "0" + t; x = 0; if (st == D) break; }
    int b = t[x] - '0';
    if (NX[st][b] < 0) { r.halt = true; aut[k].tr[2 * s + q] = r; return; }
    t[x] = '0' + WR[st][b]; x += DR[st][b]; st = NX[st][b];
  }
  res = t.substr(p);
  if (k == TAIL) { while (!res.empty() && res.back() == '0') res.pop_back(); tickets++; }
  else { int w = 0; while (res.size() >= 3 && res.compare(res.size() - 3, 3, "011") == 0) res.resize(res.size() - 3), w++; r.dr = w - WB; }
  if (k == LEFT && !res.empty()) die("left cluster", res);
  int nx = aut[k].get(res); r.next = nx; aut[k].tr[2 * s + q] = r;
}
static inline const Tr &step(Kind k, int s, int q) { if (!aut[k].tr[2 * s + q].known) visit(k, s, q); return aut[k].tr[2 * s + q]; }

struct Word { vector<u8> P, U, R; mpz_class n; };
struct Cl { Kind k; int s; int u, v; };          // u: parity of what it gave its right block, v: parity of its left block
struct Run { mpz_class cost, maxcost, dr, mindr; };
struct Small { long cost = 0, maxcost = 0, dr = 0, mindr = 0; };
struct St { int s; u8 u, v; bool operator==(const St &o) const { return s == o.s && u == o.u && v == o.v; } };
static bool bad, halted;
/* the same transitions, flat: state 4s + 2u + v and letter l; the letters given as bytes */
struct Fast { unsigned long long out; int next; signed char cost, dr; u8 nout, ok; };
static vector<Fast> fast[3];
static void fill(Kind k, int st, int l) { // entry 2 * st + l
  int s = st >> 2, u = st >> 1 & 1, v = st & 1, q = k == LEFT ? 1 : (l ^ v);
  const Tr r = step(k, s, q); Fast f; memset(&f, 0, sizeof f);
  if (r.halt) f.ok = 2;
  else {
    if (r.nout > 8 || abs(r.cost) > 100 || abs(r.dr) > 100) die("big transition", aut[k].name[s]);
    for (int i = 0; i < r.nout; i++) f.out |= (unsigned long long)((r.out >> i & 1) ^ u) << 8 * i;
    f.next = 4 * r.next + 2 * (u ^ (r.dr & 1)) + (v ^ (r.cost & 1)); f.cost = r.cost; f.dr = r.dr; f.nout = r.nout; f.ok = 1;
  }
  if (fast[k].size() < 8 * aut[k].name.size()) fast[k].resize(8 * aut[k].name.size() + 4096);
  fast[k][2 * st + l] = f;
}
static inline void feed(Kind k, St &c, const vector<u8> &w, vector<u8> &out, Small &a) {
  if (w.empty()) return;
  int st = 4 * c.s + 2 * c.u + c.v; size_t o = out.size(); long cost = a.cost, mc = a.maxcost, dr = a.dr, md = a.mindr;
  if (fast[k].size() < 8 * aut[k].name.size()) fast[k].resize(8 * aut[k].name.size() + 4096);
  const u8 *p = w.data(), *e = p + w.size(); out.resize(o + 2 * w.size() + 64); size_t cap = out.size() - 8; u8 *b = out.data();
  for (; p < e; p++) {
    const Fast *f = &fast[k][2 * st + *p];
    if (__builtin_expect(f->ok != 1, 0)) { if (!f->ok) { fill(k, st, *p); f = &fast[k][2 * st + *p]; } if (f->ok == 2) { halted = true; return; } }
    if (__builtin_expect(o > cap, 0)) { out.resize(2 * out.size()); cap = out.size() - 8; b = out.data(); }
    memcpy(b + o, &f->out, 8); o += f->nout; cost += f->cost; dr += f->dr; st = f->next;
    if (cost > mc) mc = cost; if (dr < md) md = dr;
  }
  out.resize(o); a.cost = cost; a.maxcost = mc; a.dr = dr; a.mindr = md; c.s = st >> 2; c.u = st >> 1 & 1; c.v = st & 1;
}
static void addrun(Run &R, const Small &a) {
  mpz_class t = R.cost + a.maxcost; if (t > R.maxcost) R.maxcost = t; R.cost += a.cost;
  t = R.dr + a.mindr; if (t < R.mindr) R.mindr = t; R.dr += a.dr;
}
static void addpow(Run &R, const Small &a, const mpz_class &n) {
  if (n == 0) return;
  mpz_class t = R.cost + a.maxcost; if (a.cost > 0) t += (n - 1) * a.cost; if (t > R.maxcost) R.maxcost = t; R.cost += n * a.cost;
  t = R.dr + a.mindr; if (a.dr < 0) t += (n - 1) * a.dr; if (t < R.mindr) R.mindr = t; R.dr += n * a.dr;
}
static size_t maxU = 0, maxL = 0;
static void through(Cl &cl, const Word &w, Word &o, Run &R) {
  St c{cl.s, (u8)cl.u, (u8)cl.v}; Kind k = cl.k; o.P.clear(); o.U.clear(); o.R.clear(); o.n = 0;
  { Small a; feed(k, c, w.P, o.P, a); if (halted) return; addrun(R, a); }
  if (w.n > 0) {
    vector<St> seen; vector<Small> sm; vector<size_t> at; vector<u8> buf; long i = 0; int start = -1;
    bool small = w.n < 2000000000; long lim = small ? w.n.get_si() : -1;
    for (;;) {
      if (i == lim) break;
      for (size_t j = 0; j < seen.size(); j++) if (seen[j] == c) { start = j; break; }
      if (start >= 0) break;
      if (i > 3000) { bad = true; return; }
      seen.push_back(c); at.push_back(buf.size()); Small a; feed(k, c, w.U, buf, a); if (halted) return; sm.push_back(a); i++;
    }
    size_t s0 = start < 0 ? seen.size() : start;
    for (size_t j = 0; j < s0; j++) addrun(R, sm[j]);
    if (start < 0) o.P.insert(o.P.end(), buf.begin(), buf.end());
    else {
      size_t L = seen.size() - start; o.P.insert(o.P.end(), buf.begin(), buf.begin() + at[start]);
      mpz_class left = w.n - (long)start, q; unsigned long rem = mpz_fdiv_q_ui(q.get_mpz_t(), left.get_mpz_t(), L);
      Small per; for (size_t j = start; j < seen.size(); j++) { const Small &a = sm[j]; if (per.cost + a.maxcost > per.maxcost) per.maxcost = per.cost + a.maxcost; per.cost += a.cost;
        if (per.dr + a.mindr < per.mindr) per.mindr = per.dr + a.mindr; per.dr += a.dr; }
      addpow(R, per, q);
      vector<u8> U(buf.begin() + at[start], buf.end());
      while (!U.empty() && U.size() % 2 == 0 && memcmp(&U[0], &U[U.size() / 2], U.size() / 2) == 0) { U.resize(U.size() / 2); q *= 2; }
      c = seen[start];
      if (U.empty()) q = 0;
      if (q <= 2) { for (long j = 0; j < q.get_si(); j++) o.P.insert(o.P.end(), U.begin(), U.end()); q = 0; U.clear(); }
      o.U = U; o.n = q; vector<u8> &tgt = q > 0 ? o.R : o.P;
      for (unsigned long j = 0; j < rem; j++) { Small a; feed(k, c, w.U, tgt, a); if (halted) return; addrun(R, a); }
      Small a; feed(k, c, w.R, tgt, a); if (halted) return; addrun(R, a);
      goto end;
    }
  }
  { Small a; feed(k, c, w.R, o.P, a); if (halted) return; addrun(R, a); }
end:
  if (o.U.size() > maxU) maxU = o.U.size(); if (o.P.size() + o.R.size() > maxL) maxL = o.P.size() + o.R.size();
  cl.s = c.s; cl.u = c.u; cl.v = c.v;
}

static vector<Cl> C; static vector<mpz_class> N; // N[i]: block between C[i] and C[i+1]
static mpz_class sweeps, lastT; static vector<mpz_class> delta;
static void retail(int i) { if (i > 0) C[i].v = mpz_odd_p(N[i - 1].get_mpz_t()) ? 1 : 0; C[i].u = 0; }
static string cells(int i) { return aut[C[i].k].name[C[i].s]; }
static bool advance(const mpz_class &T) { // T sweeps at once; false (nothing changed) if a block may get short
  Word w, o; w.U = {1}; w.n = T; bad = halted = false; vector<Cl> nc; vector<Run> rs;
  size_t i = 0;
  for (; i < C.size(); i++) {
    Cl c = C[i]; c.u = 0; Run r; through(c, w, o, r); if (bad || halted) return false;
    if (i > 0) { mpz_class t = N[i - 1] + rs[i - 1].mindr - r.maxcost; if (t < MINB) return false; }
    nc.push_back(c); rs.push_back(std::move(r)); std::swap(w, o);
    if (w.P.empty() && w.n == 0 && w.R.empty()) { i++; break; }
  }
  if (i < C.size() && i > 0 && N[i - 1] + rs[i - 1].mindr < MINB) return false;
  delta.assign(nc.size(), 0);
  for (size_t j = 0; j < nc.size(); j++) {
    C[j] = nc[j]; if (j < N.size()) { delta[j] = rs[j].dr; if (j + 1 < nc.size()) delta[j] -= rs[j + 1].cost; N[j] += delta[j]; }
  }
  for (size_t j = 0; j < C.size() && j <= nc.size(); j++) retail(j);
  sweeps += T; lastT = T; return true;
}
static bool tidy(bool join) { // cut long runs out of clusters, drop empty clusters, join over short blocks
  bool ch = false;
  for (size_t i = 1; i < C.size(); i++) {
    string s = cells(i); size_t p = string::npos, e = 0;
    for (size_t a = 0; a + 3 <= s.size(); a++) { if (s.compare(a, 3, "011")) continue; size_t b = a; while (b + 3 <= s.size() && !s.compare(b, 3, "011")) b += 3; if (b - a >= 3 * CUT) { p = a; e = b; break; } a = b - 1; }
    bool tail = C[i].k == TAIL;
    if (p != string::npos) {
      string l = s.substr(0, p), r = s.substr(e);
      C[i] = Cl{MID, aut[MID].get(l), 0, 0}; Kind k = tail ? TAIL : MID;
      C.insert(C.begin() + i + 1, Cl{k, aut[k].get(r), 0, 0}); N.insert(N.begin() + i, mpz_class((long)(e - p) / 3)); ch = true; continue;
    }
    if (!tail && s.empty()) { N[i - 1] += N[i]; N.erase(N.begin() + i); C.erase(C.begin() + i); i--; ch = true; continue; }
  }
  if (join) for (size_t i = 1; i + 1 < C.size(); i++) if (N[i] < MINB + 14) {
    string s = cells(i); for (long k = 0; k < N[i].get_si(); k++) s += "011"; s += cells(i + 1); Kind k = C[i + 1].k;
    C[i] = Cl{k, aut[k].get(s), 0, 0}; C.erase(C.begin() + i + 1); N.erase(N.begin() + i); ch = true; i--;
  }
  if (ch) for (size_t j = 0; j < C.size(); j++) retail(j);
  return ch;
}
static string show(size_t lim) { string o; for (size_t i = 1; i < C.size() && i < lim; i++) { o += (N[i - 1].get_str().size() > 40 ? "2^" + std::to_string(mpz_sizeinbase(N[i - 1].get_mpz_t(), 2)) : N[i - 1].get_str()); o += " " + (cells(i).empty() ? string("-") : cells(i)) + " "; } return o; }
static string full() { string o; char b[40]; for (size_t i = 1; i < C.size(); i++) { snprintf(b, 40, "%s", ""); o += "(" + N[i - 1].get_str() + ")" + cells(i); } return o; }
/* the direct run: the tape at the start of sweep S0 */
static string direct(long S0) {
  vector<u8> t(1 << 22, 0); long x = t.size() * 3 / 4, lo = x, hi = x; int st = A; long n = 0;
  for (;;) { int b = t[x]; t[x] = WR[st][b]; x += DR[st][b]; st = NX[st][b];
    if (x > hi) hi = x; if (x < lo) { lo = x; if (st == D && ++n == S0) break; } }
  string s; for (long i = x; i <= hi; i++) s += '0' + t[i]; while (s.back() == '0') s.pop_back(); return s;
}
static void load(const string &s) {
  C.clear(); N.clear(); C.push_back(Cl{LEFT, aut[LEFT].get(""), 0, 0}); size_t p = 0; while (!s.compare(p, 3, "011")) p += 3;
  N.push_back(mpz_class((long)p / 3)); C.push_back(Cl{TAIL, aut[TAIL].get(s.substr(p)), 0, 0});
  tidy(true); for (size_t j = 0; j < C.size(); j++) retail(j);
}
static string flat() { string o; for (size_t i = 1; i < C.size(); i++) { for (long k = 0; k < N[i - 1].get_si(); k++) o += "011"; o += cells(i); } return o; }
int main(int c, char **v) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) { const char *p = TM + 7 * s + 3 * b; WR[s][b] = p[0] - '0'; DR[s][b] = p[1] == 'R' ? 1 : -1; NX[s][b] = p[2] == '-' ? -1 : p[2] - 'A'; }
  string cmd = c > 1 ? v[1] : ""; long S0 = 400;
  if (cmd == "check") { // check K: from sweep 400, with steps of 1, 2, ... sweeps, against the direct run
    long to = atol(v[2]); load(direct(S0)); sweeps = S0; srand(1); long cmp = 0;
    while (sweeps < to) { long T = 1 + rand() % (1 + rand() % 3000); if (sweeps + T > to) T = to - sweeps.get_si(); while (T > 1 && !advance(T)) T /= 2; if (T == 1 && !advance(1)) { if (halted) { puts("HALT"); return 1; } if (!tidy(true)) die("stuck", show(40)); continue; }
      tidy(false); long S = sweeps.get_si(); if (rand() % 20 == 0 || S == to) { cmp++; if (flat() != direct(S)) { printf("MISMATCH at sweep %ld\n %s\n", S, show(60).c_str()); return 1; } } }
    printf("%ld tapes compared, all equal, last at sweep %s; %zu clusters; states %zu %zu\n%s\n", cmp, sweeps.get_str().c_str(), C.size(), aut[1].name.size(), aut[2].name.size(), show(60).c_str()); return 0;
  }
  if (cmd == "run") { // run BITS SECONDS: until 2^BITS sweeps
    size_t bits = atol(v[2]); double sec = atof(v[3]); load(direct(S0)); sweeps = S0; mpz_class T = 1; long adv = 0, fail = 0, joins = 0; clock_t t0 = clock(); size_t next = 32;
    bool est = false;
    while (mpz_sizeinbase(sweeps.get_mpz_t(), 2) <= bits) {
      if (T < 1) T = 1; if (T > sweeps / 8) T = sweeps / 8;
      if (!advance(T)) { fail++;
        if (T == 1) { if (halted) { printf("HALT in the sweep after %s\n%s\n", sweeps.get_str().c_str(), full().c_str()); return 1; }
          if (!tidy(true)) die("stuck", show(40)); joins++; T = sweeps / 64; continue; }
        if (est && T > 4096) { T -= 2048; est = false; } else T /= 2; continue; }
      adv++; tidy(false);
      // the first block to run out, by the rates of this stretch
      mpz_class best = 0; bool any = false;
      for (size_t i = 0; i < delta.size() && i < N.size(); i++) if (delta[i] < 0) { mpz_class t = (N[i] - MINB) * lastT / (-delta[i]); if (!any || t < best) best = t, any = true; }
      if (any && lastT >= 256) { T = best; est = true; if (T > 64 * lastT) T = 64 * lastT; else { mpz_class g = T / lastT + 1; T -= g * 512; if (T < 1) T = best / 2; } } else { T = lastT * 8; est = false; }
      size_t b = mpz_sizeinbase(sweeps.get_mpz_t(), 2);
      double el = double(clock() - t0) / CLOCKS_PER_SEC;
      if (b >= next || el > sec) { printf("2^%zu sweeps: %zu clusters, %ld advances, %ld failed, %ld joins, %ld end windows, states %zu %zu, words %zu %zu, %.1f s\n", b, C.size(), adv, fail, joins, tickets, aut[1].name.size(), aut[2].name.size(), maxU, maxL, el);
        fflush(stdout); while (next <= b) next += next / 2; if (el > sec) break; }
    }
    printf("%s\n", show(24).c_str()); return 0;
  }
  puts("usage: chain check N | run BITS SECONDS"); return 2;
}
