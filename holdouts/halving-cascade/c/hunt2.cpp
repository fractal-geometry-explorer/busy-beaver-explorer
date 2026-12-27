// Halt hunt for the nine machines of holdouts/halving-cascade/README.md (sections 5 and 7), second version.
// Two of them are run as their mirror images, so that the core's sweeps go the same way in all nine.
// Exact simulation on a tape of runs (w)^n of words w of any length up to MAXW cells: far from the left end the tape
// is a few dozen long stretches of repeated words, which hunt.cpp (words of 2 cells only) crosses piece by piece.
//
// Crossing rule: in state s, moving in direction d, with the c cells ctx behind the head, k copies of w are crossed
// and the head comes out in state s with ctx behind it again, leaving the word o (|o| = k|w|).  Each rule is found by
// direct simulation of these c + k|w| cells, during which the head must not leave them on the near side.  By
// induction it then crosses mk copies, leaving (o)^m.  Every other step is a single machine step.  A stretch in which
// a logged event could occur is never crossed by a rule.  The compaction pass only rewrites the tape's description.
// Step counts are exact (128 bits).
// usage: hunt2 MACHINE STEPS [ops]      STEPS: 1e20 or an exact integer; stops at exactly that step
// State in $LR_CKPT/state2.txt (else state.txt of hunt.cpp, else ./seed2.txt with ./seed_events.txt, else the blank
// tape), events in events.txt.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
#include <unordered_map>
#include <csignal>
#include <unistd.h>
using namespace std;
typedef unsigned __int128 u128;
typedef unsigned long long u64;
static const int MAXW = 256, MAXP = 24, NOISE = 6000;
struct Item { int w; u64 n; };
struct Rule { signed char known, ok, look; int k, out, mul; u64 cost; };   // k copies of w become mul copies of word out;
                                           // look: valid only while 4 more cells of the run lie ahead (event check)
static vector<string> W; static unordered_map<string, int> Wid; static vector<vector<Rule>> RT;
static int intern(const string &s) {
  auto f = Wid.find(s); if (f != Wid.end()) return f->second;
  int id = W.size(); W.push_back(s); Wid[s] = id; RT.push_back({}); return id;
}
static int wr[6][2], mv[6][2], nx[6][2];
static vector<Item> S[2];
static int st = 0, dir = 1, SC = 2, SF = 5; static u128 steps = 0; static u64 ops = 0, noise = 0; static size_t low[2] = {0, 0};   // low[d]: size of S[d] at its lowest since the last compaction
static string events, ckdir;
static string dec(u128 x) { if (!x) return "0"; string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; } return string(s.rbegin(), s.rend()); }
static u128 undec(const char *p) { u128 r = 0; for (; *p; p++) r = r * 10 + (*p - '0'); return r; }
static inline void pushcell(int d, int c) {
  vector<Item> &T = S[d];
  if (!T.empty() && T.back().w < 2 && T.back().n == 1) {
    int o = T.back().w; T.pop_back();
    int id = d == 0 ? 2 + 2 * o + c : 2 + 2 * c + o;
    if (!T.empty() && T.back().w == id) T.back().n++; else T.push_back({id, 1});
  } else T.push_back({c, 1});
}
static inline void pushrun(int d, int w, u64 n) {
  vector<Item> &T = S[d];
  if (W[w].size() == 1) { while (n--) pushcell(d, w); return; }
  if (!T.empty() && T.back().w == w) T.back().n += n; else T.push_back({w, n});
}
static inline int popcell(int d) {
  vector<Item> &T = S[d];
  if (T.empty()) return 0;
  int w = T.back().w;
  if (--T.back().n == 0) T.pop_back();
  if (w < 2) return w;
  if (w < 6) { int a = (w - 2) >> 1, b = (w - 2) & 1; T.push_back({d == 0 ? a : b, 1}); return d == 0 ? b : a; }
  const string &s = W[w]; int L = s.size();
  if (d == 0) { for (int i = 0; i < L - 1; i++) pushcell(0, s[i] - '0'); return s[L - 1] - '0'; }
  for (int i = L - 1; i > 0; i--) pushcell(1, s[i] - '0');
  return s[0] - '0';
}
// the k cells nearest the head on side d, nearest first; cells past the end of the stack are '-'
static void peek(int d, int k, char *out) {
  int got = 0;
  for (int i = (int)S[d].size() - 1; i >= 0 && got < k; i--) {
    const string &s = W[S[d][i].w]; int L = s.size();
    for (u64 r = 0; r < S[d][i].n && got < k; r++) for (int j = 0; j < L && got < k; j++) out[got++] = d == 1 ? s[j] : s[L - 1 - j];
  }
  while (got < k) out[got++] = '-';
}
static bool like(char c, char want) { return c == want || c == '?'; }
// which logged event does state q reading c (having moved right) show, given the next cells a[0..3] ('?' unknown)
static const char *evt(int q, int c, const char *a) {
  if (c == 1 && nx[q][1] >= 0 && mv[q][1] == -1 && a[3] != '-') {
    if (q == SC && like(a[0], '0') && like(a[1], '0')) return "S1";
    if (q == SF && like(a[0], '1') && like(a[1], '1') && like(a[2], '0') && like(a[3], '0')) return "S2";
    if (q == SF && like(a[0], '0') && like(a[1], '0')) return "S3";
  }
  if (c == 0 && q == SF && mv[q][0] == 1 && like(a[0], '0') && like(a[1], '0') && like(a[2], '1')) return "V4";
  return 0;
}
static void findrule(Rule &r, int s, int d, int w, int c, const char *ctx, int k0 = 1, int k1 = 6) {    // ctx nearest first
  r.known = 1; r.ok = r.look = 0; const string u = W[w]; int L = u.size();
  for (int k = k0; k <= k1 && k * L <= 4 * MAXW; k++) {
    string t; for (int i = 0; i < k; i++) t += u;
    string cx(ctx, c); if (d == 1) { cx = string(cx.rbegin(), cx.rend()); t = cx + t; } else t += cx;
    int N = t.size(), p = d == 1 ? c : k * L - 1, q = s, last = d == 1 ? 1 : -1; u64 cost = 0;
    while (p >= 0 && p < N && cost < 200000) {
      int b = t[p] - '0'; if (nx[q][b] < 0) return;
      if (last == 1) { char a[4]; for (int j = 0; j < 4; j++) a[j] = p + 1 + j < N ? t[p + 1 + j] : '?';
        if (evt(q, b, a)) { if (d == 0 && p + 4 >= N) return;    // these cells lie behind the head: unknown
          for (int j = 0; j < 4; j++) if (p + 1 + j >= N) a[j] = u[(p + 1 + j - N) % L]; if (evt(q, b, a)) return; r.look = 1; } }
      t[p] = '0' + wr[q][b]; last = mv[q][b]; p += last; q = nx[q][b]; cost++;
    }
    if (d == 1 ? p != N : p != -1) return;
    if (q != s || (d == 1 ? t.substr(N - c) : t.substr(0, c)) != cx) continue;
    string o = d == 1 ? t.substr(0, N - c) : t.substr(c);
    int O = o.size(), per = O; for (int e = L == 2 ? 2 : 1; e < O; e++) if (O % e == 0) { bool g = true; for (int i = e; i < O && g; i++) g = o[i] == o[i - e]; if (g) { per = e; break; } }
    if (per == 1) per = 2 <= O && O % 2 == 0 ? 2 : O;
    if (per > MAXW) return;
    int id = intern(o.substr(0, per));
    r.ok = 1; r.k = k; r.out = id; r.mul = O / per; r.cost = cost; return;
  }
}
static const int CL[3] = {0, 2, 4}, CO[3] = {0, 1, 5};
static u64 wide = 0, wideok = 0;
// use rule r (c cells of context ctx) on the run at the head; false if it does not apply
static bool apply(const Rule &r, int d1, int c, const char *ctx, u128 maxsteps) {
  Item top = S[d1].back(); int L = W[top.w].size();
  u64 av = top.n, res = r.look ? (3 + L) / L : 0; av = av > res ? av - res : 0;
  if (!r.ok || av < (u64)r.k) return false;
  u64 m = av / r.k; u128 room = (maxsteps - steps) / r.cost; if (room < m) m = (u64)room;
  if (!m) return false;
  for (int j = 0; j < c; j++) popcell(1 - d1);
  if (S[d1].back().n == m * r.k) S[d1].pop_back(); else S[d1].back().n -= m * r.k;
  pushrun(1 - d1, r.out, m * r.mul);
  for (int j = c - 1; j >= 0; j--) pushcell(1 - d1, ctx[j] - '0');
  steps += (u128)m * r.cost; return true;
}
// Wide rules: the head eats a stretch while bouncing back up to 256 cells.  Tried only when the head stands before the
// same run in the same state with the same 32 cells behind it as at an earlier moment, k copies later.
static unordered_map<string, Rule> WR; struct Seen { u64 n, h; }; static unordered_map<int, Seen> seen;
static bool crosswide(int d1, u128 maxsteps) {
  Item top = S[d1].back(); static char ctx[257]; peek(1 - d1, 32, ctx); u64 h = 1469598103934665603ULL;
  for (int j = 0; j < 32; j++) { if (ctx[j] == '-') return false; h = (h ^ ctx[j]) * 1099511628211ULL; }
  Seen &z = seen[top.w * 12 + st * 2 + d1]; u64 pn = z.n, ph = z.h; z.n = top.n; z.h = h;
  if (ph != h || pn <= top.n || pn - top.n > 8) return false;
  int k = pn - top.n, Lk = k * W[top.w].size(); if (Lk > MAXW) return false;
  for (int c = 8; c <= 256; c *= 2) {
    peek(1 - d1, c, ctx); if (memchr(ctx, '-', c)) return false;
    string key = to_string(top.w) + "," + to_string(st) + "," + to_string(d1) + "," + to_string(k) + "," + string(ctx, c);
    auto f = WR.find(key);
    if (f == WR.end()) { if (WR.size() > 200000) WR.clear(); Rule r; findrule(r, st, d1, top.w, c, ctx, k, k); wide++; wideok += r.ok; f = WR.emplace(key, r).first; }
    if (f->second.ok) { string cx(ctx, c); return apply(f->second, d1, c, cx.data(), maxsteps); }
  }
  return false;
}
static bool cross(u128 maxsteps) {
  int d1 = dir == 1 ? 1 : 0; if (S[d1].empty()) return false;
  Item top = S[d1].back(); if (top.w < 2) return false;
  char ctx[4]; bool have = false;
  for (int ci = 0; ci < 3; ci++) {
    int c = CL[ci], code = 0;
    if (c) { if (!have) { peek(1 - d1, 4, ctx); have = true; } bool bad = false; for (int j = 0; j < c; j++) { if (ctx[j] == '-') bad = true; code = code * 2 + (ctx[j] == '1'); } if (bad) return false; }
    if (RT[top.w].empty()) RT[top.w].assign(6 * 2 * 21, Rule());
    int ix = (st * 2 + d1) * 21 + CO[ci] + code;
    Rule r = RT[top.w][ix];
    if (!r.known) { findrule(r, st, d1, top.w, c, ctx); RT[top.w][ix] = r; }
    if (apply(r, d1, c, ctx, maxsteps)) return true;
  }
  return top.n >= 8 && crosswide(d1, maxsteps);
}
// Compaction of the top M items of S[d]: repeated groups of items become one run; runs absorb equal cells next to them.
static void compact(int d, size_t M) {
  vector<Item> &T = S[d]; if (T.size() < 6) return;
  size_t lo = T.size() > M ? T.size() - M : 0, N = T.size() - lo;
  vector<Item> a(T.begin() + lo, T.end()); T.resize(lo);
  if (d == 1) for (size_t i = 0; i < N / 2; i++) swap(a[i], a[N - 1 - i]);     // reading order
  auto eq = [&](size_t i, size_t j) { return a[i].w == a[j].w && a[i].n == a[j].n; };
  vector<Item> b;
  for (size_t i = 0; i < N;) {
    size_t bp = 0, bl = 0;
    if ((u128)a[i].n * W[a[i].w].size() <= (u64)MAXW)
      for (size_t p = 2; p <= (size_t)MAXP && i + 3 * p <= N; p++) {
        if (!eq(i, i + p) || !eq(i + 1, i + 1 + p)) continue;
        size_t k = 0; while (i + p + k < N && eq(i + k, i + p + k)) k++;
        if (k >= 2 * p && k + p > bl) { u128 len = 0; for (size_t j = 0; j < p; j++) len += (u128)a[i + j].n * W[a[i + j].w].size(); if (len <= (u128)MAXW) { bp = p; bl = k + p; break; } }
      }
    if (bp) {
      string s; for (size_t j = 0; j < bp; j++) for (u64 r = 0; r < a[i + j].n; r++) s += W[a[i + j].w];
      b.push_back({intern(s), bl / bp}); i += bl / bp * bp;
    } else b.push_back(a[i++]);
  }
  // absorb: around each run of a long word, whole copies of the word found in the neighbouring small items; and
  // w^n t v^m with w = tu, v = ut becomes w^(n+m) t
  auto big = [&](const Item &x) { return x.w >= 6; };
  vector<Item> c;
  auto addstr = [&](const string &s) { for (size_t i = 0; i + 1 < s.size(); i += 2) { int id = 2 + 2 * (s[i] - '0') + (s[i + 1] - '0'); if (!c.empty() && c.back().w == id) c.back().n++; else c.push_back({id, 1}); } if (s.size() % 2) c.push_back({s.back() - '0', 1}); };
  for (size_t i = 0; i < b.size();) {
    c.push_back(b[i]); i++;
    if (!big(c.back())) continue;
    while (true) {                                                             // c.back() is a long-word run
      const string w = W[c.back().w]; string s; size_t j = i;
      while (j < b.size() && s.size() < w.size() && !big(b[j]) && (u128)b[j].n * W[b[j].w].size() <= (u64)MAXW) { for (u64 r = 0; r < b[j].n; r++) s += W[b[j].w]; j++; }
      if (s.size() >= w.size() && s.compare(0, w.size(), w) == 0) {
        c.back().n++; string rest = s.substr(w.size());
        // put the rest back in front of b[j]
        vector<Item> keep; swap(keep, c); addstr(rest); size_t need = c.size();
        if (need <= j - i) { size_t p = j - need; for (size_t q = 0; q < need; q++) b[p + q] = c[q]; swap(keep, c); i = p; continue; }
        vector<Item> tmp = c; swap(keep, c); for (auto &x : tmp) c.push_back(x); i = j; break;
      }
      if (s.size() < w.size() && j < b.size() && big(b[j]) && W[b[j].w].size() == w.size() && w.compare(0, s.size(), s) == 0 && W[b[j].w] == w.substr(s.size()) + s) {
        c.back().n += b[j].n; b[j].n = 0;
        vector<Item> keep; swap(keep, c); addstr(s); vector<Item> tmp = c; swap(keep, c);
        size_t need = tmp.size(); if (need <= j + 1 - i) { size_t p = j + 1 - need; for (size_t q = 0; q < need; q++) b[p + q] = tmp[q]; i = p; continue; }
        for (auto &x : tmp) c.push_back(x);
        i = j + 1; break;
      }
      break;
    }
  }
  if (d == 1) for (size_t i = 0; i < c.size() / 2; i++) swap(c[i], c[c.size() - 1 - i]);
  for (auto &x : c) { if (!T.empty() && T.back().w == x.w && x.w >= 2) T.back().n += x.n; else T.push_back(x); }
}
static u128 ncells() { u128 c = 0; for (int d = 0; d < 2; d++) for (auto &it : S[d]) c += (u128)it.n * W[it.w].size(); return c; }
static void put(const char *name, const string &body) {
  string fin = ckdir + "/" + name, tmp = fin + ".tmp"; FILE *f = fopen(tmp.c_str(), "w"); if (!f) exit(6);
  if (fwrite(body.data(), 1, body.size(), f) != body.size() || fflush(f)) exit(6);
  fsync(fileno(f)); fclose(f); if (rename(tmp.c_str(), fin.c_str())) exit(6);
}
static void save(bool halted) {
  string b = dec(steps) + " " + to_string(st) + " " + to_string(dir) + " " + to_string(ops) + " " + (halted ? "1" : "0") + "\n";
  for (int d = 0; d < 2; d++) { b += to_string(S[d].size()) + "\n"; for (auto &it : S[d]) b += W[it.w] + " " + to_string(it.n) + "\n"; }
  put("events.txt", events); put("state2.txt", b + "END\n");
  int ne = 0, n3 = 0; for (size_t i = 0; i < events.size(); i++) { if (events[i] == '\n') ne++; if (events[i] == 'S' && events[i + 1] == '3') n3++; }
  put("PROGRESS", "steps=" + dec(steps) + " macro=" + to_string(ops) + " cells=" + dec(ncells()) + " items=" + to_string(S[0].size() + S[1].size()) + " events=" + to_string(ne) + " S3=" + to_string(n3) + (halted ? " HALTED" : "") + "\n");
}
static void load() {
  FILE *f = fopen((ckdir + "/state2.txt").c_str(), "r"); bool v2 = f; if (!f) f = fopen((ckdir + "/state.txt").c_str(), "r");
  bool seed = false; if (!f) { f = fopen("seed2.txt", "r"); v2 = seed = f; }       // a job may start from a state in src/
  if (!f) return;
  char sb[64], ws[MAXW + 44]; int h; if (fscanf(f, "%63s %d %d %llu %d", sb, &st, &dir, &ops, &h) != 5) exit(5); steps = undec(sb);
  for (int d = 0; d < 2; d++) {
    size_t n; if (fscanf(f, "%zu", &n) != 1) exit(5);
    while (n--) { u64 k; int a, b;
      if (v2) { if (fscanf(f, "%299s %llu", ws, &k) != 2) exit(5); S[d].push_back({intern(ws), k}); }
      else { if (fscanf(f, "%d %d %llu", &a, &b, &k) != 3) exit(5); if (k) S[d].push_back({2 + 2 * a + b, k}); else S[d].push_back({a, 1}); } }
  }
  char e[8]; if (fscanf(f, "%7s", e) != 1 || strcmp(e, "END")) exit(5); fclose(f);
  f = fopen(seed ? "seed_events.txt" : (ckdir + "/events.txt").c_str(), "r"); if (f) { int c; while ((c = fgetc(f)) != EOF) events += (char)c; fclose(f); }
  if (h) { printf("already halted\n"); exit(0); }
  u128 c0 = ncells(); compact(0, S[0].size()); compact(1, S[1].size()); if (ncells() != c0) { fprintf(stderr, "compaction changed the tape length\n"); exit(7); }
}
static volatile sig_atomic_t term = 0;
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: hunt2 MACHINE STEPS [ops]\n"); return 2; }
  const char *m = argv[1];
  // the core's states c and a (section 7), and whether the table is read in a mirror
  static const struct { const char *m; char c, a; bool mir; } NINE[] = {
    {"1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF", 'C', 'A', false}, {"1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC", 'B', 'F', false},
    {"1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE", 'B', 'F', false}, {"1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC", 'F', 'C', false},
    {"1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF", 'A', 'D', false}, {"1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD", 'F', 'D', false},
    {"1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---", 'D', 'B', true}, {"1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA", 'E', 'C', true},
    {"1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF", 'C', 'A', false}};
  int k9 = -1; for (int i = 0; i < 9; i++) if (!strcmp(m, NINE[i].m)) k9 = i;
  if (k9 < 0) { fprintf(stderr, "not one of the nine machines\n"); return 2; }
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) { const char *p = m + s * 7 + r * 3; if (p[2] == '-') { nx[s][r] = -1; continue; } wr[s][r] = p[0] - '0'; mv[s][r] = (p[1] == 'R') != NINE[k9].mir ? 1 : -1; nx[s][r] = p[2] - 'A'; }
  SF = NINE[k9].a - 'A'; SC = nx[NINE[k9].c - 'A'][0];   // S1 is seen in the state after c, S2 and S3 in a
  for (const char *s : {"0", "1", "00", "01", "10", "11"}) intern(s);
  u128 maxsteps; if (argv[2][0] == '1' && argv[2][1] == 'e') { maxsteps = 1; for (int i = atoi(argv[2] + 2); i > 0; i--) maxsteps *= 10; } else maxsteps = undec(argv[2]);
  u64 maxops = argc > 3 ? (u64)atof(argv[3]) : ~0ULL;
  const char *ck = getenv("LR_CKPT"); ckdir = ck ? ck : "."; const char *dl = getenv("LR_DEADLINE"); double deadline = dl ? atof(dl) : 0;
  signal(SIGTERM, [](int) { term = 1; });
  load(); time_t last = time(0); u64 it = 0; maxops = maxops == ~0ULL ? maxops : ops + maxops;
  while (steps < maxsteps && ops < maxops) {
    if ((++it & 0xFFFFF) == 0) {
      time_t now = time(0);
      if (term) { save(false); return 10; }
      if (now - last >= 240) { save(false); last = now; }
      if (deadline && now > deadline - 60) { save(false); while (!term) sleep(1); return 10; }   // the wrapper ends the chunk
    }
    ops++;
    if (S[0].size() < low[0]) low[0] = S[0].size();
    if (S[1].size() < low[1]) low[1] = S[1].size();
    if (cross(maxsteps)) continue;
    noise++;
    int d01 = dir == 1 ? 1 : 0, c = popcell(d01);
    if (dir == 1) {
      char a[4]; bool look = c == 1 ? (nx[st][1] >= 0 && mv[st][1] == -1 && (st == SC || st == SF)) : (st == SF && mv[st][0] == 1);
      if (look) { peek(1, 4, a); const char *k = evt(st, c, a);
        if (k) { char x[9]; peek(1, 8, x); x[8] = 0; for (int j = 0; j < 8; j++) if (x[j] == '-') x[j] = 0;
          events += string(k) + " step=" + dec(steps + 1) + " state=" + char('A' + st) + " ahead=" + x + "\n"; } }
    }
    if (nx[st][c] < 0) { S[d01].push_back({c, 1}); events += "HALT step=" + dec(steps + 1) + " state=" + char('A' + st) + "\n"; save(true); printf("HALT %s\n", dec(steps + 1).c_str()); return 0; }
    int nd = mv[st][c]; pushcell(nd == 1 ? 0 : 1, wr[st][c]); st = nx[st][c]; dir = nd; steps++;
    if (noise >= (u64)NOISE) { noise = 0; for (int d = 0; d < 2; d++) { compact(d, S[d].size() - low[d] + 2 * MAXP); low[d] = S[d].size(); } }
  }
  save(false); printf("reached %s steps, ops %llu words %zu wide rules %llu of %llu tried, no halt\n", dec(steps).c_str(), ops, W.size(), wideok, wide);
  return steps < maxsteps ? 10 : 0;
}
