/* walls: C++ version of py/walls.py, the wall-and-defect simulator of 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA.
 * The two crossing shortcuts and the remembered windows are the same (see py/walls.py); numbers are 64-bit, the step
 * count 128-bit.
 *
 *   walls run N                     N sweeps from blank tape; a line at every power of 2 and at the end
 *   walls snaps N                   "step tokens" at every sweep, to compare with py/walls.py or c/leftsnaps.c
 *   walls random SEED RUNS SWEEPS   random starting tapes as in `walls.py random` (another generator): prints every
 *                                   halting tape, then visits to the right end and halts, by sweep number (powers of 2)
 *   walls clock N                   N sweeps from blank tape: is the low part (separators 1 to 6 and the short blocks
 *                                   exactly, n0 and n2 by parity) the same as 64 sweeps before?  Prints the last sweep
 *                                   where it is not, and the shortest n6 seen, by sweep number (powers of 2)
 *                                   A run stops early ("settled") when its last 300 visits brought no window that is new
 *                                   in that run: a halt needs a window not seen before
 * A visit to the right end is a window that contains the end of the tape; `run` and `random` also count the visits
 * whose window is new in that run.
 * Build: g++ -O2 -std=c++17 -o walls walls.cpp        Trust level: trusted computation.
 */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using std::string;
using std::vector;
static const char *TM = "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA";
static int W[6][2], DR[6][2], NX[6][2];
struct Item { int64_t n; string s; };  // a run of n blocks (s empty) or cells s
struct Res { int st; vector<Item> l, r; int64_t steps; bool ended, halt; };
static const int C = 3;
static const char *BL = "100", *BR = "011";

static void tok(const string &s, const char *w, vector<Item> &out) {
  size_t i = 0, p = 0;
  while (i < s.size()) {
    int64_t k = 0;
    while (s.compare(i + 3 * k, 3, w) == 0 && i + 3 * k + 3 <= s.size()) k++;
    if (k) {
      if (i > p) out.push_back({0, s.substr(p, i - p)});
      out.push_back({k, ""});
      i += 3 * k; p = i;
    } else i++;
  }
  if (p < s.size()) out.push_back({0, s.substr(p)});
}

static Res raw(int st, const string &ls, const string &rs, bool lcut, bool rcut) {
  int padl = lcut ? 0 : 16, padr = rcut ? 0 : 40;
  string t = string(padl, '0') + ls + rs + string(padr, '0');
  long pos = padl + ls.size(), lo = padl, hi = (long)t.size() - padr; int64_t n = 0; bool first = true;
  Res R; R.ended = R.halt = false;
  for (;;) {
    int b = t[pos] - '0';
    if (!first) {
      if (st == 3 && pos < lo && !lcut) {
        string c = t.substr(pos);
        if (!rcut) c.erase(c.find_last_not_of('0') + 1);
        R.st = st; tok(c, BR, R.r); R.steps = n; R.ended = true; return R;
      }
      if (rcut && b == 0 && (st == 0 || st == 3) && hi > pos && (hi - pos) % 3 == 0) {
        bool ok = true;
        for (long i = pos; i < hi && ok; i++) ok = t[i] == BR[(i - pos) % 3];
        if (ok) break;
      }
      if (lcut && b == 1 && st == 3 && pos > 0 && pos % 3 == 0) {
        bool ok = true;
        for (long i = 0; i < pos && ok; i++) ok = t[i] == BL[i % 3];
        if (ok) break;
      }
    }
    first = false;
    if (NX[st][b] < 0) { R.halt = true; R.steps = n; return R; }
    int w = W[st][b], d = DR[st][b];
    st = NX[st][b]; t[pos] = '0' + w; pos += d; n++;
    if (pos < 0 || pos >= (long)t.size() || n > 10000000) { fprintf(stderr, "window too small: %s %s\n", ls.c_str(), rs.c_str()); exit(2); }
  }
  string l = t.substr(0, pos), r = t.substr(pos);
  if (!lcut && l.find('1') >= (size_t)padl) l = l.substr(padl);
  if (!rcut) r.erase(r.find_last_not_of('0') + 1);
  R.st = st; tok(l, BL, R.l); tok(r, BR, R.r); R.steps = n;
  return R;
}

static std::unordered_map<string, Res> memo;

struct Sim {
  vector<Item> L, R;  // R reversed: R.back() is next to the head
  int st = 0; __int128 steps = 0; int64_t sweeps = 0, ends = 0, fresh = 0, lastfresh = 0; std::unordered_set<const Res *> seen; bool ended = false, halted = false;
  static void pushL(vector<Item> &v, const Item &x) {
    if (!v.empty() && v.back().s.empty() == x.s.empty()) { v.back().n += x.n; v.back().s += x.s; } else v.push_back(x);
  }
  static void pushR(vector<Item> &v, const Item &x) {
    if (!v.empty() && v.back().s.empty() == x.s.empty()) { v.back().n += x.n; v.back().s = x.s + v.back().s; } else v.push_back(x);
  }
  string key;
  void step() {
    if ((st == 0 || st == 3) && !R.empty() && R.back().n >= 2 * C) {
      int64_t k = R.back().n - C;
      R.back().n = C; pushL(L, {k, ""}); steps += 3 * (__int128)k;
      if (k & 1) st = 3 - st;
      return;
    }
    if (st == 3 && !R.empty() && !R.back().s.empty() && R.back().s[0] == '1' && !L.empty() && L.back().n >= 2 * C) {
      int64_t k = L.back().n - C;
      L.back().n = C; steps += 7 * (__int128)k;
      string old = "0" + R.back().s; R.pop_back();
      vector<Item> fw; tok(old, BR, fw);
      while (!fw.empty()) { pushR(R, fw.back()); fw.pop_back(); }
      if (k > 1) pushR(R, {k - 1, ""});
      pushR(R, {0, "11"});
      return;
    }
    string ls, rs; bool lcut = false, rcut = false;
    while (!L.empty()) {
      Item it = L.back(); L.pop_back();
      if (it.s.empty()) {
        int64_t m = it.n;
        if (m >= 2 * C) { L.push_back({m - C, ""}); m = C; lcut = true; }
        string q; for (int64_t i = 0; i < m; i++) q += BL;
        ls = q + ls;
        if (lcut) break;
      } else ls = it.s + ls;
    }
    while (!R.empty()) {
      Item it = R.back(); R.pop_back();
      if (it.s.empty()) {
        int64_t m = it.n;
        if (m >= 2 * C) { R.push_back({m - C, ""}); m = C; rcut = true; }
        for (int64_t i = 0; i < m; i++) rs += BR;
        if (rcut) break;
      } else rs += it.s;
    }
    key.assign(1, char('A' + st)); key += lcut ? '|' : '^'; key += ls; key += rcut ? '>' : '$'; key += rs;
    auto f = memo.find(key);
    if (f == memo.end()) f = memo.emplace(key, raw(st, ls, rs, lcut, rcut)).first;
    const Res &r = f->second;
    if (!rcut) { ends++; if (seen.insert(&r).second) { fresh++; lastfresh = ends; } }
    steps += r.steps;
    if (r.halt) { halted = true; return; }
    st = r.st;
    for (auto &x : r.l) pushL(L, x);
    for (size_t i = r.r.size(); i-- > 0;) pushR(R, r.r[i]);
    if (r.ended) { sweeps++; ended = true; }
  }
  bool sweep() { ended = false; while (!ended && !halted) step(); return !halted; }
  string text(size_t maxitems = (size_t)-1) const {
    string o; size_t c = 0;
    for (size_t i = R.size(); i-- > 0 && c < maxitems; c++) { if (!o.empty()) o += ' '; o += R[i].s.empty() ? std::to_string(R[i].n) : R[i].s; }
    return o;
  }
};
static string dec(__int128 x) { string s; do { s = char('0' + (int)(x % 10)) + s; x /= 10; } while (x); return s; }

int main(int argc, char **argv) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *t = TM + 7 * s + 3 * b;
    if (t[2] == '-') { NX[s][b] = -1; continue; }
    W[s][b] = t[0] - '0'; DR[s][b] = t[1] == 'R' ? 1 : -1; NX[s][b] = t[2] - 'A';
  }
  string cmd = argc > 1 ? argv[1] : "";
  if (cmd == "run" || cmd == "snaps") {
    int64_t N = atoll(argv[2]); Sim s;
    for (int64_t k = 1; k <= N; k++) {
      if (!s.sweep()) { printf("HALT in sweep %lld at step %s\n", (long long)k, dec(s.steps).c_str()); return 0; }
      if (cmd == "snaps") printf("%s %s\n", dec(s.steps).c_str(), s.text().c_str());
      else if ((k & (k - 1)) == 0 || k == N) {
        printf("sweep %lld step %s right-end visits %lld (%lld new) windows %zu separators %zu\n", (long long)k, dec(s.steps).c_str(),
               (long long)s.ends, (long long)s.fresh, memo.size(), s.R.size() / 2);
        fflush(stdout);
      }
    }
    if (cmd == "run") printf("tape: %s\n", s.text().c_str());
  } else if (cmd == "clock") {
    int64_t N = atoll(argv[2]), lastbad = 0, mn = INT64_MAX; Sim s; vector<string> old(64);
    for (int64_t k = 1; k <= N; k++) {
      if (!s.sweep()) { printf("HALT in sweep %lld\n", (long long)k); return 0; }
      string q; int64_t n6 = 0;
      for (size_t i = 0; i < 13 && i < s.R.size(); i++) {
        const Item &x = s.R[s.R.size() - 1 - i];
        if (i == 12) n6 = x.s.empty() ? x.n : 0;
        else { q += x.s.empty() ? std::to_string((i == 0 || i == 4) ? x.n % 2 : x.n) : x.s; q += ' '; }
      }
      if (n6 < mn) mn = n6;
      if (q != old[k % 64]) { lastbad = k; old[k % 64] = q; }
      if ((k & (k - 1)) == 0 || k == N) {
        printf("to sweep %lld: last sweep off the 64-sweep period %lld; shortest n6 since the last line %lld\n", (long long)k, (long long)lastbad, (long long)mn);
        fflush(stdout); mn = INT64_MAX;
      }
    }
  } else if (cmd == "random" && argc > 4) {
    std::mt19937_64 g(atoll(argv[2])); int64_t runs = atoll(argv[3]), sw = atoll(argv[4]);
    auto rnd = [&](int a, int b) { return a + (int)(g() % (uint64_t)(b - a + 1)); };
    const char *RD[3] = {"1", "01", "111"};
    int64_t vis[64] = {0}, fre[64] = {0}, hal[64] = {0}, act[64] = {0}, tot = 0;
    for (int64_t r = 0; r < runs; r++) {
      vector<Item> t; t.push_back({rnd(1, 9), ""});
      for (int i = rnd(2, 8); i > 0; i--) { t.push_back({0, RD[rnd(0, 2)]}); t.push_back({rnd(1, 7), ""}); }
      Sim s; s.R.assign(t.rbegin(), t.rend()); s.st = 3;
      string start = s.text(); int64_t last = 0, lastf = 0;
      for (int64_t k = 0; k < sw; k++) {
        bool ok = s.sweep(); int b = k ? 64 - __builtin_clzll(k) : 0;
        vis[b] += s.ends - last; last = s.ends; fre[b] += s.fresh - lastf; lastf = s.fresh;
        if ((k & (k - 1)) == 0) act[b]++;
        if (!ok) { hal[b]++; tot++; printf("HALT sweep %lld step %s tape %s\n", (long long)k + 1, dec(s.steps).c_str(), start.c_str()); fflush(stdout); break; }
        if (s.ends - s.lastfresh > 300) break;
      }
      if (memo.size() > 3000000) memo.clear();
    }
    printf("%lld runs of %lld sweeps: %lld halted\n", (long long)runs, (long long)sw, (long long)tot);
    for (int b = 0; b < 64; b++) if (vis[b]) printf("sweeps %lld to %lld: %lld runs not settled, %lld visits, %lld new windows, %lld halts\n", b ? 1LL << (b - 1) : 0LL, (1LL << b) - 1 < sw ? (1LL << b) - 1 : (long long)sw - 1, (long long)act[b], (long long)vis[b], (long long)fre[b], (long long)hal[b]);
  } else { fprintf(stderr, "usage: walls run N | snaps N | clock N | random SEED RUNS SWEEPS\n"); return 1; }
  return 0;
}
