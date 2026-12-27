// One exact accelerated simulator for three machines that share one transition table. See README.md next to this file.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using std::string; using std::vector;
typedef mpz_class Z;

// The common table, written with the state names of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC.
static const char *TABLE = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC";
// Per machine: its name, the state it starts in (in the common names), the seam (the cell right of the last word x01 of
// the counter L, relative to the start cell) and the number of raw steps after which the tape is read into the model.
struct Machine { const char *name; int start; long seam, raw; };
static const Machine MACHINES[3] = {
  {"1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE", 3, 1, 10000000},
  {"1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD", 4, 4, 10000000},
  {"1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC", 0, 6, 10000000}};
enum { A, B, C, D, E, F };
static int WR[6][2], MV[6][2], NX[6][2];

[[noreturn]] static void die(const string &s) { printf("STOP %s\n", s.c_str()); fflush(stdout); exit(2); }
static string str(const Z &z) { return z.get_str(); }
static double lg(const Z &z) { if (z == 0) return 0; long e; double d = mpz_get_d_2exp(&e, z.get_mpz_t()); return log10(d) + e * log10(2.0); }

// ---------------------------------------------------------------- the counter L left of the seam
// Rows of words x01. Between two flips L goes through two phases, written here with the digits 2 words apart.
// phase 0: top digit 1, then w digits u;  phase 1: a word 0 on top, then w+1 digits u.
struct Counter {
  int mode, phase; long w; Z u;                       // mode 0: leaves in A, 1: leaves in E
  Z size() const { return Z(1) << (phase ? w + 1 : w); }
  string row() const {                                // farthest word first
    long d = phase ? w + 1 : w; string s = phase ? "0" : (mode ? "11" : "1");
    if (!phase) { s = "1"; if (!mode) s += "1"; else s += "1"; }
    string r;
    for (long i = d - 1; i >= 0; i--) { r += mpz_tstbit(u.get_mpz_t(), i) ? '1' : '0'; r += '1'; }
    if (!mode) r.pop_back();                          // A-mode: the lowest digit is the nearest word
    return s + r;
  }
  bool read(const string &r) {
    for (mode = 0; mode < 2; mode++) for (phase = 0; phase < 2; phase++) for (w = 1; w < 60; w++) {
      long d = phase ? w + 1 : w; size_t head = phase ? 1 : 2, len = head + 2 * d - (mode ? 0 : 1);
      if (r.size() != len) continue;
      u = 0;
      for (long i = 0; i < d; i++) if (r[head + 2 * i] == '1') u += Z(1) << (d - 1 - i);
      if (row() == r) return true;
    }
    return false;
  }
  Z visitsLeft() const { Z n = size() - 1 - u; if (!phase) n += Z(1) << (w + 1); return n; }   // further exits in this mode
  static Z ones(const Z &b) { return b - mpz_popcount(b.get_mpz_t()); }                      // sum of trailing ones below b
  Z advance(Z n) {                                    // n visits; returns their steps
    Z cost = 0; long base = mode ? 11 : 5;
    while (n > 0) {
      base = mode ? 11 : 5;
      Z room = size() - 1 - u, m = n < room ? n : room;
      cost += m * base + 12 * (ones(u + m) - ones(u)); u += m; n -= m;
      if (n == 0) break;
      cost += 12 * w + (mode ? (phase ? 17 : 13) : (phase ? 11 : 7)); n -= 1; u = 0;
      if (phase) { phase = 0; if (mode) w++; mode ^= 1; } else phase = 1;
    }
    return cost;
  }
};

// ---------------------------------------------------------------- the tape right of the seam
enum { LIT, RUN, NUM };
struct Item {
  int type; string c;                                 // LIT: cells, back() is nearest to the head
  int w; Z k;                                         // RUN: k copies of the 4-cell word w;  NUM: k digits
  int sys; Z v;                                       // NUM: base-3 number, lowest digit on the left
  long id = 0, touched = 0;                           // which run or number this is; NUM: when it was last read or rewritten
  Z lost = 0;                                         // RUN: how many copies were ever taken from it
};
static const char *DIG[2][3] = {{"1001", "1000", "1011"}, {"0110", "0010", "1110"}};
static int TOK[2][3]; static int DIGIT[2][16];
static const int INC[2] = {E, A};                     // entering a number from the left in this state adds 1
static int num4(const char *s) { return (s[0] - 48) * 8 + (s[1] - 48) * 4 + (s[2] - 48) * 2 + s[3] - 48; }
static string word4(int w) { string s(4, '0'); for (int i = 0; i < 4; i++) if (w >> (3 - i) & 1) s[i] = '1'; return s; }

struct Pass { int kind; int w, out, st; long n; };     // kind 0 ok, 1 halts, 2 loops
static Pass PASS[16][2][6];
static Pass passWord(int w, int dir, int st) {
  string s = word4(w); int p = dir > 0 ? 0 : 3; long n = 0;
  while (p >= 0 && p < 4) {
    int b = s[p] - 48; if (NX[st][b] < 0) return {1, 0, 0, 0, 0};
    s[p] = 48 + WR[st][b]; p += MV[st][b]; st = NX[st][b]; if (++n > 5000) return {2, 0, 0, 0, 0};
  }
  return {0, num4(s.c_str()), p < 0 ? -1 : 1, st, n};
}
// The counting rule of both number systems, checked from the table: 0 -> 1 -> 2 and 2 -> 0 with a carry to the right.
static int LOOK[2] = {-1, -1}, BACK[2][2]; static long COST[2][3];        // return state for a digit 0 or 1; steps of each case
static void checkCounting() {
  for (int s = 0; s < 2; s++) {
    for (int d = 0; d < 2; d++) {
      Pass p = PASS[TOK[s][d]][1][INC[s]];
      if (p.kind || p.out != -1 || p.w != TOK[s][d + 1]) die("counting rule: digit");
      BACK[s][d] = p.st; COST[s][d] = p.n;
    }
    Pass p = PASS[TOK[s][2]][1][INC[s]];
    if (p.kind || p.out != 1) die("counting rule: carry goes on");
    long extra = p.n; int w = p.w;
    if (p.st != INC[s]) {                             // first a look at the next digit, which must not change it
      Pass l0 = PASS[TOK[s][0]][1][p.st];
      for (int d = 0; d < 3; d++) {
        Pass l = PASS[TOK[s][d]][1][p.st];
        if (l.kind || l.out != -1 || l.w != TOK[s][d] || l.st != l0.st || l.n != l0.n) die("counting rule: look");
      }
      Pass g = PASS[w][0][l0.st]; if (g.kind || g.out != 1 || g.st != INC[s]) die("counting rule: after the look");
      LOOK[s] = p.st; extra += l0.n + g.n; w = g.w;
    }
    long n = -1;
    for (int r : {BACK[s][0], BACK[s][1]}) {
      Pass q = PASS[w][0][r];
      if (q.kind || q.out != -1 || q.w != TOK[s][0] || q.st != BACK[s][0] || (n >= 0 && n != q.n)) die("counting rule: way back");
      n = q.n;
    }
    COST[s][2] = extra + n;
  }
}
static Z countCost(int s, const Z &v) {               // steps of all increments from 0 to v
  Z t = v, c = 0, q;
  while (t > 0) { q = t / 3; c += COST[s][0] * ((t + 2) / 3) + COST[s][1] * ((t + 1) / 3) + COST[s][2] * q; t = q; }
  return c;
}
static long ndig(const Z &v) { if (v == 0) return 0; long n = mpz_sizeinbase(v.get_mpz_t(), 3); Z p; mpz_ui_pow_ui(p.get_mpz_t(), 3, n - 1); return v < p ? n - 1 : n; }
static Z pow3(long n) { Z p; mpz_ui_pow_ui(p.get_mpz_t(), 3, n); return p; }

static int SMALL = 8;                                 // shorter runs and numbers are kept as cells
struct Tape {
  vector<Item> side[2];                               // [1] right of the head, back() nearest; [0] left of it (empty between bounces)
  Z steps = 0, numSteps = 0;                          // numSteps: steps spent counting inside numbers
  long clock = 0, ids = 0, taints = 0;                // clock: visits simulated; taints: how often a number was read digit by digit
  Z peels = 0;                                        // bound on how much any run length has moved
  static Item lit(const string &c) { Item i; i.type = LIT; i.c = c; return i; }
  Item run(int w, const Z &k) { Item i; i.type = RUN; i.w = w; i.k = k; i.id = ++ids; return i; }
  static void merge(Item &a, const Item &b) { if (b.k > a.k) { a.id = b.id; a.lost = b.lost; } a.k += b.k; }     // equal words side by side
  Item num(int s, const Z &k, const Z &v) { Item i; i.type = NUM; i.sys = s; i.k = k; i.v = v; i.id = ++ids; i.touched = clock; return i; }
  void taint(Item &i) { i.touched = clock; taints++; }
  void pushCell(int sd, char c) {
    auto &v = side[sd]; if (v.empty() || v.back().type != LIT) v.push_back(lit("")); v.back().c += c;
  }
  void pushWord(int sd, int w) {                      // put a word on a side, nearest cell on top
    string s = word4(w); if (sd == 1) std::reverse(s.begin(), s.end()); for (char c : s) pushCell(sd, c);
  }
  // Does the return state matter? Follow both states through the cells on the left until they agree.
  bool sameReturn(int r1, int r2) {
    auto &v = side[0]; if (v.empty() || v.back().type != LIT) return false;
    string a = v.back().c.substr(v.back().c.size() > 12 ? v.back().c.size() - 12 : 0), b = a; int p = a.size() - 1, q = p;
    int n = a.size();
    for (int i = 0; i < 60; i++) {
      if (p == q && r1 == r2 && a == b) return true;
      if (p < 0 || q < 0 || p >= n || q >= n) return false;
      int x = a[p] - 48, y = b[q] - 48; if (NX[r1][x] < 0 || NX[r2][y] < 0) return false;
      a[p] = 48 + WR[r1][x]; p += MV[r1][x]; r1 = NX[r1][x];
      b[q] = 48 + WR[r2][y]; q += MV[r2][y]; r2 = NX[r2][y];
    }
    return false;
  }
  // The head enters the right part in state st; returns the state in which it leaves to the left, or -1 on a halt.
  int bounce(int st) {
    clock++;
    int dir = 1; long n = 0;
    for (;;) {
      auto &from = side[dir > 0]; auto &to = side[dir < 0];
      if (from.empty()) { if (dir < 0) { steps += n; return st; } pushCell(1, '0'); }
      Item &it = from.back();
      if (it.type == LIT) {
        if (it.c.empty()) { from.pop_back(); continue; }
        int b = it.c.back() - 48; it.c.pop_back(); if (it.c.empty()) from.pop_back();
        if (NX[st][b] < 0) { steps += n; return -1; }
        n++; int m = MV[st][b]; pushCell(m < 0, 48 + WR[st][b]); st = NX[st][b]; dir = m; continue;
      }
      if (it.type == RUN) {
        const Pass &p = PASS[it.w][dir > 0][st];
        if (p.kind == 0 && p.out == dir && p.st == st) {
          steps += p.n * it.k; Item r = it; r.w = p.w; from.pop_back(); to.push_back(r); continue;
        }
        int w = it.w; it.k -= 1; it.lost += 1; if (it.k == 0) from.pop_back(); peels++; pushWord(dir > 0, w); continue;
      }
      // a number
      if (it.v == 0) { Item r = run(TOK[it.sys][0], it.k); from.back() = r; taints++; continue; }
      if (dir > 0) {
        if (st == INC[it.sys] && (it.k > 1000000 || it.v + 1 < pow3(it.k.get_si()))) {
          Z v = it.v; int s = it.sys, d = mpz_fdiv_ui(v.get_mpz_t(), 3), r;
          if (d == 2) { while (mpz_fdiv_ui(v.get_mpz_t(), 3) == 2) { numSteps += COST[s][2]; v /= 3; } r = BACK[s][0]; numSteps += COST[s][mpz_fdiv_ui(v.get_mpz_t(), 3)]; }
          else { r = BACK[s][d]; numSteps += COST[s][d]; }
          it.v += 1; st = r; dir = -1;
          if (BACK[s][0] != BACK[s][1] && !sameReturn(BACK[s][0], BACK[s][1])) taint(it);
          continue;
        }
        if (st == LOOK[it.sys]) {                     // the first digit sends the head back unchanged
          const Pass &p = PASS[TOK[it.sys][0]][1][st]; steps += p.n; st = p.st; dir = -1; continue;
        }
        taint(it); int d = mpz_fdiv_ui(it.v.get_mpz_t(), 3), s = it.sys; long z = 0;
        while (it.v > 0 && mpz_fdiv_ui(it.v.get_mpz_t(), 3) == (unsigned)d) { it.v /= 3; it.k -= 1; z++; }
        if (it.k == 0) from.pop_back(); else if (it.v == 0) { Item r = run(TOK[s][0], it.k); from.back() = r; }
        from.push_back(run(TOK[s][d], z)); continue;
      }
      taint(it); long len = ndig(it.v); Z z = it.k - len; int s = it.sys;
      if (z > 0) { it.k = len; from.push_back(run(TOK[s][0], z)); continue; }
      Z p = pow3(len - 1), t = it.v / p; int d = t.get_si(); it.v -= t * p; it.k -= 1; if (it.k == 0) from.pop_back();
      from.push_back(run(TOK[s][d], 1));
    }
  }

  // ---- canonical form between two bounces (the tape does not change, only how it is written)
  // text form: items left to right, literals left to right
  static bool ends(const string &s, size_t end, const string &w) { return end >= w.size() && s.compare(end - w.size(), w.size(), w) == 0; }
  void canon() {
    vector<Item> in; in.swap(side[1]); std::reverse(in.begin(), in.end());
    vector<Item> v;
    auto add = [&](const string &s) { if (s.empty()) return; if (v.empty() || v.back().type != LIT) v.push_back(lit(s)); else v.back().c += s; };
    auto rep = [](int w, long k) { string s, x = word4(w); for (long i = 0; i < k; i++) s += x; return s; };
    for (auto &it : in) {
      if (it.type == LIT) { std::reverse(it.c.begin(), it.c.end()); add(it.c); }
      else if (it.type == RUN) { if (it.k <= SMALL) add(rep(it.w, it.k.get_si())); else v.push_back(it); }
      else if (it.v == 0) { if (it.k <= SMALL) add(rep(TOK[it.sys][0], it.k.get_si())); else v.push_back(run(TOK[it.sys][0], it.k)); }
      else if (it.k <= SMALL) { Z x = it.v; string s; for (long i = 0; i < it.k; i++) { s += DIG[it.sys][mpz_fdiv_ui(x.get_mpz_t(), 3)]; x /= 3; } add(s); }
      else v.push_back(it);
    }
    // literal stretches that repeat a 4-cell word more than SMALL times
    in.swap(v); v.clear();
    for (auto &it : in) {
      if (it.type != LIT) { v.push_back(it); continue; }
      const string &s = it.c; size_t n = s.size(), done = 0, i = 0;
      while (i + 4 < n) {
        size_t j = i; while (j + 4 < n && s[j] == s[j + 4]) j++;
        size_t cp = (j - i) / 4 + ((j - i) >= 4 ? 1 : 0);
        if (cp > (size_t)SMALL) { add(s.substr(done, i - done)); v.push_back(run(num4(s.c_str() + i), cp)); i += 4 * cp; done = i; }
        else i = std::max(j > i + 3 ? j - 3 : i + 1, i + 1);
      }
      add(s.substr(done));
    }
    // runs take up equal words next to them, and start as far left as possible
    in.swap(v); v.clear();
    for (size_t q = 0; q < in.size(); q++) {
      Item it = in[q];
      if (it.type != RUN) { if (it.type == LIT) add(it.c); else v.push_back(it); continue; }
      string w = word4(it.w);
      if (!v.empty() && v.back().type == RUN && v.back().w == it.w) { merge(v.back(), it); continue; }
      if (!v.empty() && v.back().type == LIT) {
        string &l = v.back().c; while (ends(l, l.size(), w)) { l.resize(l.size() - 4); it.k += 1; }
        string moved; while (!l.empty() && l.back() == w[3]) { moved.insert(moved.begin(), w[3]); w = string(1, w[3]) + w.substr(0, 3); l.pop_back(); }
        if (!moved.empty()) {                          // the run moved left: give its last cells back
          string rest = word4(it.w).substr(4 - moved.size()); it.w = num4(w.c_str());
          if (q + 1 < in.size() && in[q + 1].type == LIT) in[q + 1].c = rest + in[q + 1].c; else in.insert(in.begin() + q + 1, lit(rest));
        }
        if (l.empty()) v.pop_back();
        if (!v.empty() && v.back().type == RUN && v.back().w == it.w) { merge(v.back(), it); it = v.back(); v.pop_back(); }
      }
      if (q + 1 < in.size() && in[q + 1].type == LIT) {
        string &r = in[q + 1].c; size_t p = 0; while (r.compare(p, 4, w) == 0 && r.size() >= p + 4) { p += 4; it.k += 1; } r.erase(0, p);
        if (r.empty()) in.erase(in.begin() + q + 1);
      }
      if (q + 1 < in.size() && in[q + 1].type == RUN && in[q + 1].w == it.w) { merge(in[q + 1], it); continue; }
      v.push_back(it);
    }
    numbers(v);
    while (!v.empty()) {                               // drop blank cells at the right end
      Item &b = v.back(); if (b.type == RUN && b.w == 0) { v.pop_back(); continue; }
      if (b.type != LIT) break;
      while (!b.c.empty() && b.c.back() == '0') b.c.pop_back();
      if (!b.c.empty()) break; v.pop_back();
    }
    std::reverse(v.begin(), v.end());
    for (auto &it : v) if (it.type == LIT) std::reverse(it.c.begin(), it.c.end());
    side[1].swap(v);
  }
  // digits next to a long run of zero digits become one number
  void numbers(vector<Item> &v) {
    for (size_t q = 0; q < v.size(); q++) {
      if (v[q].type == NUM) {                          // low digits from the left, zeros from the right
        Item &x = v[q];
        if (q && v[q - 1].type == LIT) {
          string &l = v[q - 1].c; int keep = x.sys == 1 ? 4 : 0;
          while (l.size() >= 4 + (size_t)keep) {
            int d = DIGIT[x.sys][num4(l.c_str() + l.size() - 4)]; if (d < 0) break;
            if (keep && DIGIT[x.sys][num4(l.c_str() + l.size() - 8)] < 0) break;
            x.v = x.v * 3 + d; x.k += 1; taint(x); l.resize(l.size() - 4);
          }
          if (l.empty()) { v.erase(v.begin() + q - 1); q--; }
        }
        absorbRight(v, q); continue;
      }
      if (v[q].type != RUN || !q || v[q - 1].type != LIT) continue;
      int bs = -1, bo = 0; long bj = 0; string w = word4(v[q].w); const string &l = v[q - 1].c;
      for (int o = 0; o < 4; o++) {
        string x = w.substr(o) + w.substr(0, o);
        for (int s = 0; s < 2; s++) {
          if (num4(x.c_str()) != TOK[s][0]) continue;
          string t = l + w.substr(0, o); long j = 0, nz = 0; size_t e = t.size();
          while (e >= 4) { int d = DIGIT[s][num4(t.c_str() + e - 4)]; if (d < 0) break; e -= 4; j++; if (d) nz = j; }
          if (e == 0 && q >= 2 && v[q - 2].type == RUN && j <= SMALL) continue;    // a few digits between two runs
          if (s == 1 && nz == j) nz--;                  // this system keeps its lowest digit outside
          if (nz > bj) { bj = nz; bs = s; bo = o; }
        }
      }
      if (bs < 0) continue;
      string t = l + w.substr(0, bo); Z val = 0; long j = bs == 1 ? 0 : 0; (void)j;
      // take digits from the run outwards, as many as were found
      size_t e = t.size(); vector<int> ds; for (long i = 0; i < bj; i++) { ds.push_back(DIGIT[bs][num4(t.c_str() + e - 4)]); e -= 4; }
      for (int d : ds) val = val * 3 + d;
      Z zeros = v[q].k - (bo ? 1 : 0); string tail = bo ? w.substr(bo) : "";
      Item x = num(bs, zeros + bj, val); v[q - 1].c = t.substr(0, e); v[q] = x;
      if (!tail.empty()) { if (q + 1 < v.size() && v[q + 1].type == LIT) v[q + 1].c = tail + v[q + 1].c; else v.insert(v.begin() + q + 1, lit(tail)); }
      if (v[q - 1].c.empty()) { v.erase(v.begin() + q - 1); q--; }
      absorbRight(v, q);
    }
    // a number with many low zeros and few digits is written out, and so are a few digits that walk along a run
    for (size_t q = 0; q < v.size(); q++) if (v[q].type == NUM) {
      Item x = v[q]; Z u = x.v; long z = 0; while (mpz_fdiv_ui(u.get_mpz_t(), 3) == 0) { u /= 3; z++; }
      long len = ndig(u); bool bare = q >= 1 && v[q - 1].type == RUN;
      bool walk = z + len <= 4 && (bare || (q >= 2 && v[q - 1].type == LIT && v[q - 1].c.size() < 8 && v[q - 2].type == RUN));
      if (!walk && (z <= SMALL || len > SMALL)) continue;
      vector<Item> r; string s; if (walk) { for (long i = 0; i < z; i++) s += DIG[x.sys][0]; } else r.push_back(run(TOK[x.sys][0], z));
      for (long i = 0; i < len; i++) { s += DIG[x.sys][mpz_fdiv_ui(u.get_mpz_t(), 3)]; u /= 3; }
      Z hi = x.k - z - len; if (hi > 0 && hi <= SMALL) { for (long i = 0; i < hi; i++) s += DIG[x.sys][0]; hi = 0; }
      r.push_back(lit(s)); if (hi > 0) r.push_back(run(TOK[x.sys][0], hi));
      else if (q + 1 < v.size() && v[q + 1].type == LIT) { r.back().c += v[q + 1].c; v.erase(v.begin() + q + 1); }
      if (walk && !bare) { r[0].c = v[q - 1].c + r[0].c; v.erase(v.begin() + q - 1); q--; }
      v.erase(v.begin() + q); v.insert(v.begin() + q, r.begin(), r.end()); q += r.size() - 1;
    }
  }
  void absorbRight(vector<Item> &v, size_t q) {
    Item &x = v[q];
    for (;;) {
      if (q + 1 >= v.size()) return;
      Item &y = v[q + 1];
      if (y.type == RUN && y.w == TOK[x.sys][0]) { x.k += y.k; v.erase(v.begin() + q + 1); continue; }
      if (y.type == NUM && y.sys == x.sys && x.k <= 100000) { x.v += y.v * pow3(x.k.get_si()); x.k += y.k; taint(x); v.erase(v.begin() + q + 1); continue; }
      if (y.type == LIT) {
        size_t p = 0;
        while (y.c.size() >= p + 4) { int d = DIGIT[x.sys][num4(y.c.c_str() + p)]; if (d < 0 || (d > 0 && x.k > 100000)) break;
          if (d) { x.v += d * pow3(x.k.get_si()); taint(x); }
          x.k += 1; p += 4; }
        y.c.erase(0, p); if (y.c.empty()) { v.erase(v.begin() + q + 1); if (p) continue; }
      }
      return;
    }
  }
  string key() const { string s; for (auto &i : side[1]) { if (i.type == LIT) s += "L" + i.c; else if (i.type == RUN) s += "R" + word4(i.w); else s += i.sys ? "P" : "N"; } return s; }
  string show() const {                               // left to right
    string s;
    for (size_t q = side[1].size(); q-- > 0;) { const Item &i = side[1][q];
      if (i.type == LIT) s += string(i.c.rbegin(), i.c.rend()); else if (i.type == RUN) s += "(" + word4(i.w) + ")^" + str(i.k);
      else s += string("[") + (i.sys ? "P" : "N") + " digits " + str(i.k) + " value " + (i.v < 1000000000 ? str(i.v) : "~3^" + std::to_string(ndig(i.v))) + "]";
      s += ' '; }
    return s;
  }
  string cellsText() const {                          // the whole tape as cells, for checks on small tapes
    string s;
    for (size_t q = side[1].size(); q-- > 0;) { const Item &i = side[1][q];
      if (i.type == LIT) s += string(i.c.rbegin(), i.c.rend());
      else if (i.type == RUN) for (long j = 0; j < i.k; j++) s += word4(i.w);
      else { Z x = i.v; for (long j = 0; j < i.k; j++) { s += DIG[i.sys][mpz_fdiv_ui(x.get_mpz_t(), 3)]; x /= 3; } } }
    while (!s.empty() && s.back() == '0') s.pop_back();
    return s;
  }
};
struct Snap { Z at, steps, num, peels; long clock; vector<Z> a, v, lost; vector<long> id; };
struct Stats { long simulated = 0, jumps = 0, nested = 0; };

// The same written form was met at three times p, q, s, the last one now. If every part that changed was only used in a
// way that does not depend on its size, the stretch from q to s repeats; apply it as often as the sizes allow.
static bool leap(Tape &t, const Snap &p, const Snap &q, const Snap &s, const Z &left, Z &done) {
  Z per = s.at - q.at; if (q.at - p.at != per) return false;
  Z n = left / per, moved = std::max(Z(s.peels - q.peels), Z(q.peels - p.peels)), low = moved + SMALL + 3; size_t j = 0;
  Z shift = moved;
  for (auto &i : t.side[1]) {
    if (i.type == LIT) continue;
    Z d = s.a[j] - q.a[j], e = s.v[j] - q.v[j];
    if (d != q.a[j] - p.a[j] || e != q.v[j] - p.v[j]) return false;
    if (d != 0 || e != 0) {
      shift += abs(d);
      if (i.type == RUN) {
        Z need = low;                                 // what the run must keep to be used in the same way every time
        if (p.id[j] == i.id && q.id[j] == i.id) need = std::min(need, Z(s.lost[j] - p.lost[j] + SMALL + 3));
        if (p.a[j] < need || s.a[j] < need) return false;
        if (d < 0) n = std::min(n, Z((s.a[j] - need) / -d));
      }
      else {
        if (p.id[j] != i.id || i.touched > p.clock || d < 0 || e < 0) return false;
        if (e > 0 && s.a[j] < 1000000) n = std::min(n, Z((pow3(s.a[j].get_si()) - 1 - s.v[j]) / e - 1));
      }
    }
    j++;
  }
  if (n <= 0) return false;
  Z c1 = s.steps - q.steps, c0 = q.steps - p.steps, rest = s.num - q.num;
  t.steps += n * c1 + (c1 - c0) * (n * (n + 1) / 2); t.peels += n * shift; j = 0;
  for (auto &i : t.side[1]) {
    if (i.type == LIT) continue;
    i.k += n * (s.a[j] - q.a[j]); if (i.type == RUN) i.lost += n * (s.lost[j] - q.lost[j] + abs(s.a[j] - q.a[j]));
    if (i.type == NUM && s.v[j] != q.v[j]) {
      rest -= countCost(i.sys, s.v[j]) - countCost(i.sys, q.v[j]);
      Z w = i.v + n * (s.v[j] - q.v[j]); t.numSteps += countCost(i.sys, w) - countCost(i.sys, i.v); i.v = w;
    }
    j++;
  }
  t.numSteps += n * rest; done += n * per; return true;
}

// count visits, each entering the right part in state st. Returns the visits done, or -1 if the head comes back in a state
// that L has no rule for; *halt is set on a halt.
static Z drive(Tape &t, int st, const Z &count, Stats &S, bool nested, bool *halt) {
  typedef std::unordered_map<string, vector<Snap>> Seen;
  Z done = 0; Seen near, far; size_t held = 0, mask = 0; long taints = t.taints;
  while (done < count) {
    t.canon();
    {
      string key = t.key(); Snap s; s.at = done; s.steps = t.steps; s.num = t.numSteps; s.peels = t.peels; s.clock = t.clock;
      for (auto &i : t.side[1]) if (i.type != LIT) { s.a.push_back(i.k); s.v.push_back(i.type == NUM ? i.v : Z(0)); s.id.push_back(i.id); s.lost.push_back(i.lost); }
      auto look = [&](Seen &m, const string &k) {
        if (std::hash<string>()(k) & mask) return false;
        auto &h = m[k]; h.push_back(s); held++;
        if (h.size() > 3) h.erase(h.begin());
        return h.size() == 3 && leap(t, h[0], h[1], h[2], count - done, done);
      };
      if (look(near, key)) { S.jumps++; near.clear(); held = 0; mask = 0; for (auto &f : far) held += f.second.size(); continue; }
      // A number that fills up again and again: compare only times when it was just read and has the same value.
      if (nested && t.taints != taints) {
        taints = t.taints; bool hit = false;
        for (size_t q = t.side[1].size(); q-- > 0 && !hit;) if (t.side[1][q].type == NUM) {
          key += " " + str(t.side[1][q].k) + ":" + str(t.side[1][q].v); hit = look(far, key);
        }
        if (hit) { S.jumps++; S.nested++; near.clear(); far.erase(key); held = 0; mask = 0; for (auto &f : far) held += f.second.size(); continue; }
      }
      if (held > 50000) {                             // a long period: from now on keep only one form in 8 of those kept so far
        mask = 8 * mask + 7; held = 0;
        for (Seen *m : {&near, &far}) for (auto i = m->begin(); i != m->end();) if (std::hash<string>()(i->first) & mask) i = m->erase(i); else held += i++->second.size();
      }
    }
    int r = t.bounce(st); S.simulated++; done += 1;
    if (r < 0) { *halt = true; return done; }
    if (r != B && r != D) return -1;
  }
  t.canon();
  return done;
}

// ---------------------------------------------------------------- the machine itself, step by step
struct Raw {
  vector<unsigned char> c; long pos, lo, hi, seam, n = 0; int st;
  Raw(long size, int start, long seamAt) : c(size, 0), pos(size / 2), lo(size / 2), hi(size / 2), seam(size / 2 + seamAt), st(start) {}
  int step() {                                        // returns the direction of the move, 0 on a halt
    int b = c[pos], m = MV[st][b]; if (NX[st][b] < 0) return 0;
    c[pos] = WR[st][b]; pos += m; st = NX[st][b]; n++; lo = std::min(lo, pos); hi = std::max(hi, pos);
    if (lo < 9 || hi > (long)c.size() - 9) die("the raw tape is too short");
    return m;
  }
  string left() const {                               // the words x01 left of the seam, farthest first; empty if it is no such row
    long a = lo; while (a < seam && !c[a]) a++;
    while ((seam - a) % 3) a--;
    string r; for (; a < seam; a += 3) { if (c[a + 1] || !c[a + 2]) return ""; r += '0' + c[a]; }
    return r;
  }
  string right() const { long b = hi; while (b >= seam && !c[b]) b--; string r; for (long i = seam; i <= b; i++) r += '0' + c[i]; return r; }
};

// Random small tapes: a counter L of width 2 to 5 and a right part made of the words and runs of the real tapes. The
// model and the machine must agree on the whole tape and on the step count at every flip of L, and on every halt.
static int selfTest(long tapes, long seed, long limit) {
  srand48(seed); long flips = 0, halts = 0, jumps = 0, nested = 0, odd = 0, sim = 0;
  static const char *W[] = {"0110", "0010", "1110", "0011", "0001", "0111", "1001", "1000", "1011", "1101", "1100", "0", "1", "01", "10", "011"};
  static const char *HEAD[] = {"011011", "01101101", "01100110011011", "0110110011011001100110011011011100010001001101101101101101101"};
  for (long q = 0; q < tapes; q++) {
    SMALL = 3 + lrand48() % 6; string r = HEAD[lrand48() % 4];
    for (int part = 1 + lrand48() % 3; part-- > 0;) {
      for (long k = 2 + lrand48() % 14; k-- > 0;) r += "0110";
      for (long k = lrand48() % 6; k-- > 0;) r += W[lrand48() % (lrand48() % 3 ? 6 : 16)];
    }
    r += "1"; Counter L; L.mode = 0; L.phase = 0; L.w = 2 + lrand48() % 4; L.u = 0;
    if (limit >= 100000000) {                         // long runs: the shape of the real tape with a short first block
      SMALL = 3; r = HEAD[lrand48() % 3]; for (long k = 3 + lrand48() % 3; k-- > 0;) r += "0110";
      r += "11"; for (int k = 0; k < 4; k++) r += DIG[1][lrand48() % 3];
      for (long k = 12 + lrand48() % 30; k-- > 0;) r += "0110";
      r += "011"; L.w = 9 + lrand48() % 3;
    }
    Raw raw(1 << 21, A, 0); string row = L.row();
    for (size_t i = 0; i < row.size(); i++) { long a = raw.seam - 3 * (long)(row.size() - i); raw.c[a] = row[i] - '0'; raw.c[a + 2] = 1; }
    for (size_t i = 0; i < r.size(); i++) raw.c[raw.seam + i] = r[i] - '0';
    raw.lo -= 3 * row.size(); raw.hi += r.size();
    Tape t; t.side[1].push_back(Tape::lit(string(r.rbegin(), r.rend())));
    Stats S; Z left = 0; bool halt = false;
    while (raw.n < limit) {
      Z visits = L.visitsLeft() + 1, did = drive(t, L.mode ? E : A, visits, S, true, &halt);
      if (did < 0) { odd++; break; }
      left += L.advance(halt ? Z(did - 1) : did); Z total = left + t.steps + t.numSteps;
      if (total > (limit >= 100000000 ? 2 : 20) * limit) break;
      while (raw.n < total) if (!raw.step()) { printf("tape %ld: the machine halts at %ld, the model does not (%s)\n", q, raw.n, str(total).c_str()); return 3; }
      if (halt) { if (raw.step()) { printf("tape %ld: the model halts at %s, the machine does not\n", q, str(total).c_str()); return 3; } halts++; break; }
      if (raw.pos != raw.seam || raw.st != (L.mode ? E : A) || raw.left() != L.row() || raw.right() != t.cellsText()) { printf("tape %ld: different tapes at step %s\n", q, str(total).c_str()); return 3; }
      flips++;
    }
    jumps += S.jumps; nested += S.nested; sim += S.simulated;
  }
  printf("%ld tapes: %ld flips and %ld halts agree with the machine, %ld jumps (%ld of them over whole fillings of a number), %ld visits simulated; %ld tapes left the model\n", tapes, flips, halts, jumps, nested, sim, odd);
  return 0;
}

// The leaps over whole fillings of a number need long runs, too long for the machine itself. Here the same tapes run
// with and without them (without, only the leaps checked by selfTest are left); steps and tapes must agree at every flip.
static int nestedTest(long tapes, long seed, long width) {
  srand48(seed); long flips = 0, halts = 0; Stats S[2];
  static const char *HEAD[] = {"011011", "01101101", "01100110011011"};
  for (long q = 0; q < tapes; q++) {
    SMALL = 3 + lrand48() % 3; string r = HEAD[lrand48() % 3];
    for (long k = SMALL + 1 + lrand48() % 4; k-- > 0;) r += "0110";
    r += "11"; for (int k = 0; k < 4; k++) r += DIG[1][lrand48() % 3];
    for (long k = 12 + lrand48() % 60; k-- > 0;) r += "0110";
    r += "011"; Tape t[2]; Counter L[2]; bool halt[2] = {false, false}; Z left[2] = {0, 0};
    for (int i = 0; i < 2; i++) { t[i].side[1].push_back(Tape::lit(string(r.rbegin(), r.rend()))); L[i].mode = L[i].phase = 0; L[i].w = 10; L[i].u = 0; }
    while (L[0].w <= width && !halt[0]) {
      for (int i = 0; i < 2; i++) {
        Z did = drive(t[i], L[i].mode ? E : A, L[i].visitsLeft() + 1, S[i], i, &halt[i]);
        if (did < 0) die("the head enters L in a state other than B or D");
        left[i] += L[i].advance(did);
      }
      Z a = left[0] + t[0].steps + t[0].numSteps, b = left[1] + t[1].steps + t[1].numSteps;
      if (a != b || halt[0] != halt[1] || t[0].show() != t[1].show()) { printf("tape %ld: DIFFERENT at %s and %s\n%s\n%s\n", q, str(a).c_str(), str(b).c_str(), t[0].show().c_str(), t[1].show().c_str()); return 3; }
      flips++; halts += halt[0];
    }
  }
  printf("%ld tapes to width %ld: %ld flips agree, %ld halts; %ld visits simulated without and %ld with %ld leaps over whole fillings\n", tapes, width, flips, halts, S[0].simulated, S[1].simulated, S[1].nested);
  return 0;
}

// Start from a given tape: L at the start of the A stretch of a width, or of its E stretch if the width is followed by
// an E; the right part as show() prints it, without numbers.
static int fromTape(const string &width, long epochs, const string &text) {
  Tape t; vector<Item> v; size_t p = 0;
  while (p < text.size()) {
    size_t e = text.find(' ', p); if (e == string::npos) e = text.size();
    string x = text.substr(p, e - p); p = e + 1; if (x.empty()) continue;
    if (x[0] == '(') v.push_back(t.run(num4(x.c_str() + 1), Z(x.substr(7)))); else v.push_back(Tape::lit(string(x.rbegin(), x.rend())));
  }
  t.side[1].assign(v.rbegin(), v.rend());
  Counter L; L.mode = width.back() == 'E'; L.phase = 0; L.w = atol(width.c_str()); L.u = 0; Stats S; bool halt = false; long sim = 0;
  for (long i = 0; i < 2 * epochs; i++) {
    int mode = L.mode; long at = L.w; Z did = drive(t, mode ? E : A, L.visitsLeft() + 1, S, true, &halt);
    if (did < 0) die("the head enters L in a state other than B or D");
    if (halt) { printf("HALT in w %ld %c: %s\n", at, "AE"[mode], t.show().c_str()); return 0; }
    L.advance(did); printf("w %ld %c done: %ld visits simulated, right part %s\n", at, "AE"[mode], S.simulated - sim, t.show().c_str()); fflush(stdout); sim = S.simulated;
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 3) { printf("usage: trio MACHINE WIDTH [check | cut WIDTH0 COPIES]      MACHINE is a name or 1, 2, 3\n       trio test TAPES SEED [STEPS]\n       trio nested TAPES SEED WIDTH\n       trio from WIDTH EPOCHS TAPE        TAPE as printed at the end of a stretch\n"); return 1; }
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) { const char *x = TABLE + 7 * s + 3 * b; NX[s][b] = x[0] == '-' ? -1 : x[2] - 'A'; WR[s][b] = x[0] - '0'; MV[s][b] = x[1] == 'R' ? 1 : -1; }
  for (int w = 0; w < 16; w++) for (int d = 0; d < 2; d++) for (int s = 0; s < 6; s++) PASS[w][d][s] = passWord(w, d ? 1 : -1, s);
  memset(DIGIT, -1, sizeof DIGIT);
  for (int s = 0; s < 2; s++) for (int d = 0; d < 3; d++) { TOK[s][d] = num4(DIG[s][d]); DIGIT[s][TOK[s][d]] = d; }
  checkCounting();
  if (!strcmp(argv[1], "test")) return selfTest(atol(argv[2]), argc > 3 ? atol(argv[3]) : 1, argc > 4 ? atol(argv[4]) : 20000000);
  if (!strcmp(argv[1], "nested") && argc > 4) return nestedTest(atol(argv[2]), atol(argv[3]), atol(argv[4]));
  if (!strcmp(argv[1], "from") && argc > 4) return fromTape(argv[2], atol(argv[3]), argv[4]);
  const Machine *m = 0; for (int i = 0; i < 3; i++) if (!strcmp(argv[1], MACHINES[i].name) || argv[1] == std::to_string(i + 1)) m = &MACHINES[i];
  if (!m) die("unknown machine");
  long W = atol(argv[2]); bool check = argc > 3 && !strcmp(argv[3], "check");
  long cutAt = argc > 5 && !strcmp(argv[3], "cut") ? atol(argv[4]) : -1;
  Raw raw(1 << 24, m->start, m->seam);                // from blank tape to the first entry of the right part after m->raw steps
  for (;;) { int o = raw.step(); if (!o) { printf("HALT at step %ld\n", raw.n + 1); return 0; } if (raw.n >= m->raw && raw.pos == raw.seam && o > 0) break; }
  Counter L; if (!L.read(raw.left()) || raw.st != (L.mode ? E : A)) die("L is not in a known phase: " + raw.left());
  Tape t; { string r = raw.right(); t.side[1].push_back(Tape::lit(string(r.rbegin(), r.rend()))); }
  printf("%s\nmodel starts at step %ld, width %ld, mode %c\n", m->name, raw.n, L.w, "AE"[L.mode]);
  Z before = raw.n, left = 0; Stats S; bool halt = false;
  while (true) {
    long sim = S.simulated, w = L.w; int mode = L.mode; Z visits = L.visitsLeft() + 1, did = drive(t, mode ? E : A, visits, S, true, &halt);
    if (did < 0) die("the head enters L in a state other than B or D");
    left += L.advance(halt ? Z(did - 1) : did); Z total = before + left + t.steps + t.numSteps;
    if (halt) { printf("HALT at step %s\nright part %s\n", str(total + 1).c_str(), t.show().c_str()); return 0; }
    printf("w %ld %c done: %s steps, %ld visits simulated, right part %s\n", w, "AE"[mode], total < Z("1000000000000000000000") ? str(total).c_str() : ("10^" + std::to_string(floor(lg(total) * 100) / 100).substr(0, std::to_string(lg(total)).size() - 4)).c_str(), S.simulated - sim, t.show().c_str()); fflush(stdout);
    if (check) {
      while (raw.n < total) if (!raw.step()) die("the machine has halted");
      bool good = raw.pos == raw.seam && raw.st == (L.mode ? E : A) && raw.left() == L.row() && raw.right() == t.cellsText();
      printf("  %s step %s\n", good ? "the machine has the same tape at" : "DIFFERENT TAPE at", str(total).c_str()); fflush(stdout); if (!good) return 3;
    }
    if (cutAt >= 0 && L.w >= cutAt) {                 // an experiment, not the real run: shorten the last long run but one
      Item *last = 0, *hit = 0;                       // (side[1] is stored right to left)
      for (auto &i : t.side[1]) if (i.type != LIT && i.k > 1000) { if (!last) last = &i; else { hit = &i; break; } }
      if (hit && hit->type == RUN) { hit->k = atol(argv[5]); cutAt = -1; printf("cut to %s\n", argv[5]); }
    }
    if (L.w > W) break;
  }
  printf("no halt; %ld visits simulated, %ld jumps (%ld nested)\n", S.simulated, S.jumps, S.nested);
}
