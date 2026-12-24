// leftlang: the language of the tape left of the head of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC, and three
// checks of it.  This is evidence and a partial closure, not a proof: see "close" below and the README.
//
// The language (a deterministic automaton reading the cells from the far left up to the head):
//   - after the blank tape, blocks of 1s separated by single 0s (never two 0s in a row);
//   - the first block is a lone 1; while the head is next to it, it may be 11 or 111;
//   - every completed block has length 1 (mod 4), except one block of length 2 (mod 4), the marker;
//   - the last completed block may be irregular (length 0 or 3 mod 4, or a second block of length 2 mod 4) if at
//     most 3 cells follow it, its closing 0 included, and no further block is completed.
// The automaton also remembers the lengths of the last two completed blocks (exactly up to 4, then mod 4), which
// does not change the language but makes the closure below more precise.
//
// usage:
//   leftlang run STEPS [FROM]        the real run from blank tape: count the steps (after FROM, default 10^6) at which
//                                    the left side is outside the language
//   leftlang small TRIALS STEPS SEED the same on random small tapes of the block-size form of py/blockseq.py
//                                    (L of up to 6 values), started at a right-end moment; lists how they leave it
//   leftlang close T                 closure from the real configuration after T steps: the left side is replaced by
//                                    its automaton state, the right side is kept exact (pushdown post*, Schwoon 2002,
//                                    Algorithm 2).  A left move pops any cell the automaton allows.  Prints the
//                                    halting configurations reached and the pushes that leave the language.
//                                    With neither, the set would be closed and the machine would never halt.
//   leftlang nozz N STEPS            every tape with no two 0s in a row of up to N cells, followed by 0 1 1 and the
//                                    head in state E on the blank after it: count those that halt within STEPS
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
typedef long long ll;

static const char *MACHINE = "1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC";
static int Tw[6][2], Td[6][2], Tn[6][2];
static const int E = 4;

static void parse_machine() {
  string m = MACHINE;
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    string x = m.substr(7 * s + 3 * b, 3);
    if (x[2] == '-') { Tn[s][b] = -1; continue; }
    Tw[s][b] = x[0] - '0'; Td[s][b] = x[1] == 'R' ? 1 : -1; Tn[s][b] = x[2] - 'A';
  }
}

// ---- the automaton.  State 0 is the blank tape; -1 is "outside the language".
static const int TMAX = 3;   // cells allowed after an irregular block
static const int RC = 8;     // run lengths are exact up to 4, then counted mod 4 in 5..8
struct St {
  int in;        // 1: the last cell is a 1 (a block is open), 0: the last cell is a separating 0
  int rl;        // length of the open block
  int nm;        // markers completed (0 or 1)
  int tk, tl;    // irregular last block: kind (1: 0 mod 4, 2: 3 mod 4, 3: second 2 mod 4), cells since it closed
  int p0, p1;    // lengths of the last two completed blocks (0: none)
  bool operator<(const St &o) const { return tie(in, rl, nm, tk, tl, p0, p1) < tie(o.in, o.rl, o.nm, o.tk, o.tl, o.p0, o.p1); }
};
static vector<St> states; static map<St, int> ids; static vector<array<int, 2>> memo;
static int id_of(const St &s) {
  auto it = ids.find(s); if (it != ids.end()) return it->second;
  states.push_back(s); memo.push_back({-2, -2}); return ids[s] = states.size();
}
static int step_raw(int x, int c) {
  if (x == 0) return c ? id_of(St{1, 1, 0, 0, 0, 0, 0}) : 0;
  St s = states[x - 1], t = s;
  if (c) {
    t.in = 1; t.rl = s.in ? (s.rl == RC ? RC - 3 : s.rl + 1) : 1;
    if (s.tk) { t.tl = s.tl + 1; if (t.tl > TMAX) return -1; }
    return id_of(t);
  }
  if (!s.in || s.tk) return -1;                   // two 0s in a row, or a block completed after an irregular one
  bool first = s.p0 == 0;
  if (first && s.rl > 3) return -1;
  t.in = 0; t.rl = 0; t.p1 = s.p0; t.p0 = s.rl;
  int r = s.rl % 4;
  if (r == 2) { if (!first && s.nm == 0) t.nm = 1; else { t.tk = 3; t.tl = 1; } }
  else if (r != 1) { t.tk = r == 0 ? 1 : 2; t.tl = 1; }
  return id_of(t);
}
static int delta(int x, int c) {
  if (x < 0) return -1;
  if (x == 0) return step_raw(0, c);
  if (memo[x - 1][c] == -2) { int t = step_raw(x, c); memo[x - 1][c] = t; }
  return memo[x - 1][c];
}
static int enumerate_states() {   // returns the number of states, blank included
  id_of(St{1, 1, 0, 0, 0, 0, 0});
  for (size_t i = 0; i < states.size(); i++) { delta(i + 1, 0); delta(i + 1, 1); }
  return states.size() + 1;
}
static string name(int x) {
  if (x == 0) return "blank";
  St s = states[x - 1]; char b[120];
  snprintf(b, sizeof b, "[%s, open block %d, markers %d, irregular kind %d + %d cells, last blocks %d,%d]",
           s.in ? "in a block" : "after a 0", s.rl, s.nm, s.tk, s.tl, s.p0, s.p1);
  return b;
}

// ---- run: the real machine with the automaton state of every prefix of the tape
static int cmd_run(ll steps, ll from) {
  size_t SZ = 1 << 26; vector<unsigned char> tape(SZ, 0); vector<int> st(SZ, 0); long p = SZ / 4; int s = 0;
  map<string, ll> kinds; ll bad = 0;
  for (ll n = 1; n <= steps; n++) {
    int b = tape[p]; if (Tn[s][b] < 0) { printf("the machine halts at step %lld\n", n); return 1; }
    tape[p] = Tw[s][b]; int d = Td[s][b], s0 = s; s = Tn[s][b];
    if (d == 1) {
      int t = delta(st[p], tape[p]); st[p + 1] = t; p++;
      if (t < 0 && st[p - 1] >= 0 && n >= from) { bad++; kinds[name(st[p - 1]) + " then " + to_string(tape[p - 1]) + " written by " + string(1, 'A' + s0)]++; }
    } else p--;
  }
  for (auto &kv : kinds) printf("x%lld %s\n", kv.second, kv.first.c_str());
  printf("steps %lld to %lld: the left side leaves the language %lld times\n", from, steps, bad);
  return bad ? 1 : 0;
}

// ---- small: random small tapes  1 (0 1^(4a+1) 0 1)* 0 1^(4S+2) (0 1 0 1^(4b+1))* 0 1 1,  E on the blank after
static int cmd_small(int trials, ll steps, int seed) {
  srand(seed);
  size_t SZ = 1 << 20; vector<unsigned char> tape(SZ); vector<int> st(SZ);
  map<string, ll> kinds; map<string, string> example; ll halts = 0, left = 0;
  auto value = [&]() { int r = rand() % 10; return r < 3 ? 0 : r < 7 ? 1 : r < 9 ? 2 : 3 + rand() % 3; };
  for (int tr = 0; tr < trials; tr++) {
    fill(tape.begin(), tape.end(), 0); fill(st.begin(), st.end(), 0);
    long p = SZ / 2, lo = p; string desc = "L=";
    int nl = rand() % 7, nr = rand() % 8, S = rand() % 3;
    tape[p++] = 1;
    for (int i = 0; i < nl; i++) { int a = value(); desc += to_string(a) + ","; p++; for (int j = 0; j < 4 * a + 1; j++) tape[p++] = 1; p++; tape[p++] = 1; }
    p++; for (int j = 0; j < 4 * S + 2; j++) tape[p++] = 1;
    desc += " S=" + to_string(S) + " R=";
    for (int i = 0; i < nr; i++) { int a = value(); desc += to_string(a) + ","; p++; tape[p++] = 1; p++; for (int j = 0; j < 4 * a + 1; j++) tape[p++] = 1; }
    p++; tape[p++] = 1; tape[p++] = 1;
    int dq = 0; for (long z = lo; z < p; z++) { st[z] = dq; dq = delta(dq, tape[z]); }
    st[p] = dq;   // a start outside the language shows as the first push from state -1 being skipped below
    int s = E;
    for (ll n = 1; n <= steps; n++) {
      int b = tape[p]; if (Tn[s][b] < 0) { halts++; printf("HALT from %s\n", desc.c_str()); break; }
      tape[p] = Tw[s][b]; int d = Td[s][b], s0 = s; s = Tn[s][b];
      if (d == 1) {
        int t = delta(st[p], tape[p]);
        if (t < 0) {
          left++; string k = name(st[p]) + " then " + to_string(tape[p]) + " written by " + string(1, 'A' + s0);
          if (!kinds[k]++) { string e = desc + " at step " + to_string(n) + ": "; for (long z = p - 24; z <= p; z++) e.push_back('0' + tape[z]); example[k] = e; }
          break;
        }
        st[p + 1] = t; p++;
      } else p--;
    }
  }
  for (auto &kv : kinds) printf("x%lld %s\n      e.g. %s\n", kv.second, kv.first.c_str(), example[kv.first].c_str());
  printf("%d small tapes, %lld steps each: %lld halt, %lld leave the language\n", trials, steps, halts, left);
  return 0;
}

// ---- close: post* of the pushdown system (automaton state, machine state | exact right side)
static int cmd_close(ll T) {
  int ND = enumerate_states();
  vector<vector<pair<int, int>>> pre(ND);
  for (int x = 0; x < ND; x++) for (int c = 0; c < 2; c++) { int t = delta(x, c); if (t >= 0) pre[t].push_back({x, c}); }
  size_t SZ = 1 << 24; vector<unsigned char> tape(SZ, 0); long p = SZ / 2, lo = p, hi = p; int s = 0;
  for (ll n = 0; n < T; n++) {
    int b = tape[p]; if (Tn[s][b] < 0) { printf("the machine halts before step %lld\n", T); return 1; }
    tape[p] = Tw[s][b]; p += Td[s][b]; s = Tn[s][b]; lo = min(lo, p); hi = max(hi, p);
  }
  int dq = 0; for (long z = lo; z < p; z++) { dq = delta(dq, tape[z]); if (dq < 0) { printf("at step %lld the left side is outside the language\n", T); return 1; } }
  // automaton over stack symbols 0, 1, BOT (the blank tape from here on), EPS; control states have even ids
  const int BOT = 2, EPS = 3, FINAL = 1;
  auto ctrl = [&](int q, int ms) { return 2 * (q * 6 + ms); };
  map<pair<int, int>, int> mids; int nmid = 0;
  auto fresh = [&]() { return 2 * (nmid++) + 3; };
  auto mid = [&](int c, int g) { auto k = make_pair(c, g); auto it = mids.find(k); if (it != mids.end()) return it->second; return mids[k] = fresh(); };
  auto key = [&](ll a, ll g, ll b) { return (a << 34) | (g << 32) | b; };
  unordered_set<ll> rel; vector<vector<pair<int, int>>> out; vector<vector<int>> epsin; deque<array<int, 3>> work;
  auto ensure = [&](int q) { if ((int)out.size() <= q) { out.resize(q + 1); epsin.resize(q + 1); } };
  auto link = [&](int qm, int g, int q) {   // the second transition of a two-symbol push
    ll k = key(qm, g, q); if (rel.count(k)) return; rel.insert(k); ensure(max(qm, q)); out[qm].push_back({g, q});
    for (int p3 : epsin[qm]) work.push_back({p3, g, q});
  };
  { int prev = ctrl(dq, s); for (long z = p; z <= hi; z++) { int nx = fresh(); work.push_back({prev, (int)tape[z], nx}); prev = nx; } work.push_back({prev, BOT, FINAL}); }
  map<string, ll> escapes;
  while (!work.empty()) {
    auto t = work.front(); work.pop_front(); int a = t[0], g = t[1], q = t[2];
    ll k = key(a, g, q); if (rel.count(k)) continue; rel.insert(k); ensure(max(a, q));
    if (g == EPS) { epsin[q].push_back(a); for (auto &gq : out[q]) work.push_back({a, gq.first, gq.second}); continue; }
    out[a].push_back({g, q});
    if (a % 2) continue;
    int c = a / 2, d0 = c / 6, ms = c % 6;
    if (g == BOT) { int qm = mid(a, 0); ensure(qm); work.push_back({a, 0, qm}); link(qm, BOT, q); continue; }
    if (Tn[ms][g] < 0) continue;
    int w = Tw[ms][g], s2 = Tn[ms][g];
    if (Td[ms][g] == 1) {
      int t2 = delta(d0, w);
      if (t2 < 0) escapes[name(d0) + " then " + to_string(w) + " written by " + string(1, 'A' + ms)]++;
      else work.push_back({ctrl(t2, s2), EPS, q});
    } else for (auto &pa : pre[d0]) { int a2 = ctrl(pa.first, s2); int qm = mid(a2, pa.second); ensure(qm); work.push_back({a2, pa.second, qm}); link(qm, w, q); }
  }
  ll halting = 0, nesc = 0; set<int> used;
  for (int a = 0; a < (int)out.size(); a += 2) {
    if (out[a].empty()) continue;
    int c = a / 2, ms = c % 6; used.insert(c / 6);
    for (auto &gq : out[a]) { if (gq.first == EPS) continue; int b = gq.first == BOT ? 0 : gq.first; if (Tn[ms][b] < 0) { if (++halting <= 5) printf("HALT reachable: left %s, state %c reading %d\n", name(c / 6).c_str(), 'A' + ms, b); } }
  }
  for (auto &kv : escapes) { printf("ESCAPE x%lld: %s\n", kv.second, kv.first.c_str()); nesc += kv.second; }
  printf("from step %lld: %zu of %d automaton states used, %zu transitions; halting configurations %lld, escapes from the language %lld\n",
         T, used.size(), ND, rel.size(), halting, nesc);
  if (!halting && !nesc) printf("CLOSED: no halting configuration and no escape\n");
  return (halting || nesc) ? 1 : 0;
}

// ---- nozz: every short tape with no two 0s in a row, then 0 1 1, state E on the blank after it
static int cmd_nozz(int maxlen, ll steps) {
  vector<unsigned char> tape(1 << 20); ll total = 0, halts = 0;
  for (int len = 0; len <= maxlen; len++) for (unsigned long w = 0; w < (1UL << len); w++) {
    if (len > 0 && (!((w >> (len - 1)) & 1) || !(w & 1))) continue;   // starts and ends with a 1
    bool ok = true; for (int i = 0; i + 1 < len && ok; i++) if (!((w >> i) & 3)) ok = false;
    if (!ok) continue;
    fill(tape.begin(), tape.end(), 0); long p = tape.size() / 2;
    for (int i = len - 1; i >= 0; i--) tape[p++] = (w >> i) & 1;
    if (len > 0) p++;
    tape[p++] = 1; tape[p++] = 1;
    int s = E; ll n = 0;
    for (; n < steps; n++) { int b = tape[p]; if (Tn[s][b] < 0) break; tape[p] = Tw[s][b]; p += Td[s][b]; s = Tn[s][b]; }
    total++; if (n < steps) halts++;
  }
  printf("%lld tapes with no two 0s in a row (up to %d cells, then 0 1 1): %lld halt within %lld steps\n", total, maxlen, halts, steps);
  return halts ? 1 : 0;
}

int main(int argc, char **argv) {
  parse_machine();
  string cmd = argc > 1 ? argv[1] : "";
  if (cmd == "run" && argc >= 3) return cmd_run(atoll(argv[2]), argc > 3 ? atoll(argv[3]) : 1000000);
  if (cmd == "small" && argc >= 5) return cmd_small(atoi(argv[2]), atoll(argv[3]), atoi(argv[4]));
  if (cmd == "close" && argc >= 3) return cmd_close(atoll(argv[2]));
  if (cmd == "nozz" && argc >= 4) return cmd_nozz(atoi(argv[2]), atoll(argv[3]));
  fprintf(stderr, "usage: leftlang run STEPS [FROM] | small TRIALS STEPS SEED | close T | nozz N STEPS\n");
  return 9;
}
