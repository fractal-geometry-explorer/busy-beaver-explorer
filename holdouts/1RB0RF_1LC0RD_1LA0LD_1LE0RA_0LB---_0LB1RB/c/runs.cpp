// The rule table of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC (py/rules.py, c/runs.cpp there), one rule longer, run from
// this machine's start.  This machine is that table in a mirror, started in that table's state E: its first right-end moment
// (left-end moment here, state A on a fresh cell) is step 7 with the wall "0 0".
// The added rule ("flip at a block"): a block of 4k ones on a value place inside the wall, with nothing to do on its right,
//     0 [4k] 0 V  ->  <0>, 2k zeros, V flipped.
//   g++ -O2 -o runs runs.cpp && ./runs BOUNCES [STATEFILE [START [MODE]]]
// STATEFILE: the state is written there at the end and, if the file exists, read at the start ("-": none).
// START: a wall as tokens in quotes, e.g. "0 1 0 2 0 <1> 0 1 0 1" (default: the real run).
// MODE 1: every bounce is compared with the machine on the whole tape (small walls only).
// MODE 2: print the places of the irregular blocks whenever the marker is reached.
// A wall without a rule is run on the machine, in the first 400 bounces and in modes 1 and 2; otherwise the program stops.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <sstream>
#include <string>
#include <vector>
extern "C" {
#include "../../1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/c/bounce.c"
}
using namespace std;
typedef int64_t ll;
const ll MARK = 1LL << 50;
bool val(ll x) { return x >= 1 && x < MARK; }
struct Run { ll x, len; };                       // x in {0,1}: the word x, 1-x, x, ... of that length; else one token
struct Seq {
  deque<Run> q; ll n = 0;
  static ll last(const Run &r) { return r.x > 1 || r.x < 0 ? r.x : (r.len & 1 ? r.x : 1 - r.x); }
  static bool bin(ll x) { return x == 0 || x == 1; }
  bool empty() const { return n == 0; }
  ll back() const { return last(q.back()); }
  ll front() const { return q.front().x; }
  ll back2() const { const Run &r = q.back(); return r.len > 1 ? 1 - last(r) : last(q[q.size() - 2]); }
  ll at(ll i) const { for (const Run &r : q) { if (i < r.len) return bin(r.x) ? (i & 1 ? 1 - r.x : r.x) : r.x; i -= r.len; } return -1; }
  void pushBack(Run r) {
    if (!r.len) return;
    n += r.len;
    if (!q.empty() && bin(r.x) && bin(q.back().x) && back() == 1 - r.x) q.back().len += r.len; else q.push_back(r);
  }
  void pushFront(Run r) {
    if (!r.len) return;
    n += r.len;
    if (!q.empty() && bin(r.x) && bin(q.front().x) && q.front().x == 1 - last(r)) { q.front().x = r.x; q.front().len += r.len; }
    else q.push_front(r);
  }
  void push(ll x) { pushBack({x, 1}); }
  void put(initializer_list<ll> a) { for (ll x : a) push(x); }
  void pop() { n--; if (--q.back().len == 0) q.pop_back(); }
  void popFront() { n--; Run &r = q.front(); if (--r.len == 0) q.pop_front(); else r.x = 1 - r.x; }
  void zeros(ll k) { while (k-- > 0) push(0); }
  void clear() { q.clear(); n = 0; }
};
void F(Seq &s, ll v) { s.push(1); s.zeros(2 * v - 1); }
// all of a regular part 0 v 0 v ... flipped onto s
void flipAll(Seq &s, const Seq &V) {
  bool vp = false;                                // the next token of V is on a value place
  for (const Run &r : V.q) {
    if (Seq::bin(r.x)) { ll ones = vp ? (r.len + 1) / 2 : r.len / 2; if (ones) s.pushBack({1, 2 * ones}); if (r.len & 1) vp = !vp; }
    else { F(s, r.x); vp = !vp; }
  }
}
void append(Seq &a, Seq &b) { for (const Run &r : b.q) a.pushBack(r); b.clear(); }
void giveBack(Seq &L, Seq &R, ll keep) { while (R.n > keep) { L.push(R.front()); R.popFront(); } }
bool scan(Seq &L, Seq &R, bool &vp) {
  while (!L.empty()) {
    Run r = L.q.back(); ll x = Seq::last(r);
    if (vp ? !val(x) : x != 0) return true;
    L.q.pop_back(); L.n -= r.len; R.pushFront(r); if (r.len & 1) vp = !vp;
  }
  return false;
}
enum Kind { FAIL, LOCAL, PASS, FLIP };             // PASS has its appended pair already; FLIP lacks the final <0>
const char *why = "";
Kind local(Seq &L, Seq &R, bool vp) {
  ll v = L.back();
  if (vp) {
    if (v != 0 || R.n < 2) return FAIL;
    R.popFront(); ll c = R.front(); if (!val(c)) return FAIL; R.popFront(); L.pop();
    if (L.empty()) L.push(-4 * c); else { ll a = L.back(); L.pop(); L.push(a >= 0 ? a + c : a - 4 * c); }
    why = "merge"; return LOCAL;
  }
  if (R.empty()) return FAIL;
  ll c = R.front();
  if (!val(c)) return FAIL;
  if (val(v) && L.n >= 2 && L.back2() == 0) {
    R.popFront(); L.pop(); L.pop();
    if (L.empty()) L.push(-4); else { ll a = L.back(); L.pop(); L.push(a >= 0 ? a + 1 : a - 4); }
    L.zeros(2 * v - 1); L.push(c - 1); why = "shift"; return LOCAL;
  }
  if (val(v) && L.n >= 2 && val(L.back2())) {
    R.popFront(); L.pop(); R.pushFront({c - 1, 1}); for (ll k = 0; k < 2 * v - 1; k++) R.pushFront({0, 1});
    R.pushFront({1, 1}); R.pushFront({0, 1});
    bool p = true;
    if (!scan(L, R, p)) return FAIL;
    return local(L, R, p);
  }
  if (v >= MARK && L.n >= 2 && L.back2() >= 0 && L.back2() < MARK) {
    R.popFront(); L.pop(); ll x = L.back(); L.pop(); L.push(MARK + x); L.zeros(2 * (v - MARK)); L.push(c - 1);
    why = "marker step"; return LOCAL;
  }
  return FAIL;
}
void flipRight(Seq &L, ll S, Seq &V) {             // V = 0 v1 0 v2 ...
  if (S >= 1) { L.put({MARK, 0}); L.zeros(2 * (S - 1)); }
  else { V.popFront(); ll v = V.front(); V.popFront(); L.push(MARK + 1); L.zeros(2 * v - 1); }
  flipAll(L, V); V.clear();
}
// a block [4k] inside the wall, on a value place, with its separator
bool inner(const Seq &L, bool vp) { return vp && L.n >= 2 && L.back() < 0 && L.back() % 4 == 0 && L.back2() == 0; }
// one bounce of the wall L R, R regular
Kind step(Seq &L, Seq &R) {
  bool vp = R.n % 2 == 0;
  if (!scan(L, R, vp)) {
    if (R.n % 2 || R.empty() || R.front() != 0) return FAIL;
    L.push(0); flipAll(L, R); R.clear(); why = "flip"; return FLIP;
  }
  ll v = L.back();
  if (R.empty()) return FAIL;
  if (L.n == 1 && v < 0 && v % 4 == 0 && (vp || v == -4)) {
    L.clear();
    if (vp) L.zeros(-v / 2 + 1);
    else { ll w = R.front(); R.popFront(); L.put({0, 0, 0, MARK + 1, 0}); L.zeros(2 * (w - 1)); }
    flipAll(L, R); R.clear(); why = "flip"; return FLIP;
  }
  if (inner(L, vp)) {                              // 0 [4k] 0 V with V regular
    L.pop(); L.pop(); L.push(MARK); L.zeros(-v / 2); flipAll(L, R); R.clear(); why = "flip at a block"; return FLIP;
  }
  if (!vp || v < MARK) return local(L, R, vp);
  ll S = v - MARK; L.pop(); bool noflip = false; // noflip: the left part cannot be flipped here
  if (L.empty() || val(L.back())) {                // no separator before the marker
    Seq Q; bool p = true, brk = scan(L, Q, p);
    if (!brk) {
      if (Q.n % 2 || (Q.n && Q.front() != 0)) return FAIL;
      bool ones = Q.q.size() <= 1;
      L.push(0); flipAll(L, Q); Q.clear();
      R.popFront(); ll w = R.front(); R.popFront();
      if (S == 0) { L.push(-4 * w); R.pushBack({0, 2}); why = "left bounce"; return PASS; }
      if (ones) {
        if (S == 1) L.put({0, 0, MARK + w}); else { L.put({0, MARK, S - 2}); R.pushFront({w, 1}); R.pushFront({0, 1}); }
        R.pushBack({0, 2}); why = "left bounce"; return PASS;
      }
      R.pushFront({w, 1}); R.pushFront({0, 1});
      if (L.back2() != 0) return FAIL;
      noflip = true;
    } else {
      if (local(L, Q, p) != LOCAL) return FAIL;
      append(L, Q); L.zeros(3);
    }
  }
  if (L.n < 2 || L.back() != 0 || L.back2() < 0 || L.back2() >= MARK) return FAIL;
  ll c = L.back2();
  // is there a break in the left part that is not at a marker or at the left end?
  Seq W = L; W.pop(); if (!c) { W.pop(); if (W.empty() || W.back() != 0) noflip = true; else W.pop(); }
  Seq Q; bool p = true, brk = scan(W, Q, p); bool through = false;
  if (noflip) {}
  else if (!brk) { if (Q.n % 2 || (Q.n && Q.front() != 0)) return FAIL; L.clear(); L.push(0); flipAll(L, Q); through = true; }
  else if ((p && W.back() >= MARK) || inner(W, p) || (W.n == 1 && W.back() < 0 && (p || W.back() == -4))) {
    append(W, Q); if (step(W, Q) == FLIP) { L = W; through = true; }
  }
  if (through) { if (c) L.zeros(2); else L.put({1, 0}); flipRight(L, S, R); why = "flip"; return FLIP; }
  L.pop(); L.pop(); L.push(c + 2);
  Seq E; Kind k = step(L, E);
  if (k != LOCAL && k != PASS) return FAIL;
  append(L, E); if (k == PASS) { L.pop(); L.pop(); }
  if (S == 0) {
    R.pushBack({0, 2}); R.popFront(); ll w = R.front(); R.popFront();
    if (w == 1) { R.popFront(); ll u = R.front(); R.popFront(); L.zeros(3); L.push(MARK + u); }
    else { L.zeros(2); L.push(MARK); L.push(w - 2); }
    why = "left bounce"; return PASS;
  }
  L.zeros(3);
  if (S >= 2) { L.put({MARK, 0}); L.zeros(2 * (S - 2)); flipAll(L, R); }
  else { R.popFront(); ll w = R.front(); R.popFront(); L.push(MARK + 1); L.zeros(2 * w - 1); flipAll(L, R); }
  R.clear(); why = "left bounce, flip"; return FLIP;
}
typedef vector<ll> Vec;
Vec words(const Seq &L, const Seq &R, ll most = 1LL << 60) {
  Vec w; for (const Seq *s : {&L, &R}) for (const Run &r : s->q) for (ll i = 0; i < r.len && (ll)w.size() < most; i++) w.push_back(Seq::bin(r.x) ? (i & 1 ? 1 - r.x : r.x) : r.x);
  return w;
}
string name(ll x) { return x >= MARK ? "<" + to_string(x - MARK) + ">" : x < 0 ? "[" + to_string(-x) + "]" : to_string(x); }
string show(const Vec &w) { string s; for (ll x : w) s += name(x) + " "; return s; }
ll token(const string &s) { return s[0] == '<' ? MARK + atoll(s.c_str() + 1) : s[0] == '[' ? -atoll(s.c_str() + 1) : atoll(s.c_str()); }
Vec machine(const Vec &w) {
  const ll PAD = 4096; vector<uint8_t> t(PAD, 0);
  for (ll x : w) { t.insert(t.end(), x < 0 ? -x : x >= MARK ? 4 * (x - MARK) + 2 : 4 * x + 1, 1); t.push_back(0); }
  t.push_back(1); t.push_back(1); long pos = t.size(); t.resize(pos + 8, 0); long out[3];
  int st = bounce(t.data(), t.size(), pos, 1L << 62, out);
  if (st) { printf("THE MACHINE %s\n", st == 1 ? "HALTS" : "LEFT THE BUFFER"); exit(2); }
  ll a = 0, e = out[2]; while (!t[a]) a++; while (!t[e - 1]) e--;
  Vec r; for (ll i = a; i < e;) { ll j = i; while (j < e && t[j]) j++; ll b = j - i; r.push_back(b % 4 == 1 ? b / 4 : b % 4 == 2 ? MARK + b / 4 : -b); i = j + 1; }
  r.pop_back(); return r;
}
// markers and other irregular blocks, with their places
vector<pair<ll, ll>> irregular(const Seq &L, const Seq &R) {
  vector<pair<ll, ll>> o; ll i = 0;
  for (const Seq *s : {&L, &R}) for (const Run &r : s->q) { if (r.x < 0 || r.x >= MARK) o.push_back({i, r.x}); i += r.len; }
  if (!o.empty() && o.back().first == i - 1) o.pop_back();                 // the final <0> after a flip
  return o;
}
void markers(ll n, const char *what, const Seq &L, const Seq &R) {
  printf("M %lld %lld", (long long)n, (long long)(L.n + R.n));
  for (auto &z : irregular(L, R)) printf(" %lld:%s", (long long)z.first, name(z.second).c_str());
  printf(" ; %s\n", what);
}
ll stretch(const Seq &L, const Seq &R) {
  const Seq &s = L.empty() ? R : L; if (s.empty() || s.front() != 0) return 0;
  return s.q.front().len / 2 - (s.q.front().len % 2 == 0 && s.q.size() > 1 && s.q[1].x != 0);
}
int main(int argc, char **argv) {
  ll N = atof(argv[1]), n = 0, norule = 0; const char *file = argc > 2 && strcmp(argv[2], "-") ? argv[2] : nullptr;
  int mode = argc > 4 ? atoi(argv[4]) : 0; bool check = mode == 1, log = mode == 2;
  Seq L, R; L.put({0, 0});
  if (argc > 3 && argv[3][0]) { L.clear(); istringstream in(argv[3]); string s; while (in >> s) L.push(token(s)); }
  if (file) if (FILE *f = fopen(file, "r")) {
    long long k, m, x, l; L.clear(); if (fscanf(f, "%lld %lld", &k, &m) != 2) return 6; n = k;
    while (m-- && fscanf(f, "%lld %lld", &x, &l) == 2) L.pushBack({x, l});
    fclose(f); printf("read the state at bounce %lld, %lld blocks\n", (long long)n, (long long)L.n); }
  size_t kinds = irregular(L, R).size(); ll nextrep = 1; while (nextrep <= n) nextrep *= 2;
  while (n < N) {
    n++; Vec save; if (check || n < 400) save = words(L, R);
    Seq sL, sR; if (log && n >= 400 && L.n + R.n < 3000000) { sL = L; sR = R; }
    ll keep = -1; why = "";
    bool ok = true, vp = R.n % 2 == 0, br = scan(L, R, vp);
    if (br && R.empty() && L.back() == 0 && L.n >= 2 && L.back2() == 0) { L.pop(); L.pop(); L.push(1); why = "end step"; }
    else if (br && R.empty() && L.back() == MARK && L.n >= 3 && L.back2() == 0) {
      L.pop(); L.pop(); ll c = L.back();
      if (!val(c)) ok = false;
      else { L.pop(); L.push(c + 1); Kind k = step(L, R); ok = k == LOCAL; giveBack(L, R, 0); L.put({0, 1, 0, 0}); why = "turn"; }
    } else {
      keep = R.n; Kind k = step(L, R);
      if (k == FAIL) ok = false;
      else if (k == FLIP) L.push(MARK);
      else if (k == LOCAL) { if (R.n > keep) giveBack(L, R, keep % 2); R.pushBack({0, 2}); }
      if (k == PASS || k == FLIP) {
        auto o = irregular(L, R);
        // report flips that reach the left end (why = flip) and every change of the number of irregular blocks
        if (log) markers(n, k == PASS ? "right part kept" : why, L, R);
        else if (n > 1000 && (!strcmp(why, "flip") || o.size() != kinds || (!L.empty() && L.front() != 0))) {
          printf("bounce %lld: %s; %lld blocks, stretch %lld; irregular:", (long long)n, why, (long long)(L.n + R.n), (long long)stretch(L, R));
          for (auto &z : o) printf(" %s at %lld", name(z.second).c_str(), (long long)z.first);
          printf("; wall %s..\n", show(words(L, R, 30)).c_str()); fflush(stdout); }
        kinds = o.size();
      }
    }
    if (!ok) {
      norule++;
      if (save.empty() && sL.n + sR.n) save = words(sL, sR);
      if (save.empty()) { printf("NO RULE at bounce %lld, %lld blocks left of the break: ..%s\n", (long long)n, (long long)L.n, "" ); return 5; }
      Vec u = machine(save); L.clear(); R.clear(); for (ll x : u) L.push(x);
      if (log) markers(n, "no rule", L, R);
      printf("no rule: bounce %lld: %s=> %s\n", (long long)n, show(save).substr(0, 150).c_str(), show(u).substr(0, 150).c_str());
    } else if (check && words(L, R) != machine(save)) {
      printf("WRONG at bounce %lld (%s)\n %s\n %s\n %s\n", (long long)n, why, show(save).c_str(), show(words(L, R)).c_str(), show(machine(save)).c_str()); return 1; }
    if (n == nextrep) {
      printf("bounce %lld: %lld blocks, %zu items", (long long)n, (long long)(L.n + R.n), L.q.size() + R.q.size());
      if (n <= 1 << 25) { uint64_t h = 1469598103934665603ULL; for (ll x : words(L, R)) h = (h ^ (uint32_t)(int32_t)(x >= MARK ? x - MARK + 1000000 : x)) * 1099511628211ULL; printf(", hash %016lx", h); }
      printf("\n"); fflush(stdout); nextrep *= 2; }
  }
  printf("stopped after bounce %lld: %lld blocks, %lld bounces without a rule\n", (long long)n, (long long)(L.n + R.n), (long long)norule);
  if (file) { string tmp = string(file) + ".new"; FILE *f = fopen(tmp.c_str(), "w"); if (!f) return 6;
    fprintf(f, "%lld %zu\n", (long long)n, L.q.size() + R.q.size());
    for (Seq *s : {&L, &R}) for (Run &r : s->q) fprintf(f, "%lld %lld\n", (long long)r.x, (long long)r.len);
    if (fclose(f) || rename(tmp.c_str(), file)) return 6; }
}
