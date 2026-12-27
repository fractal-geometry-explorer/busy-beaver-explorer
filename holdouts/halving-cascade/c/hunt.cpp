// Halt hunt for the halving-cascade machines Y and Z (holdouts/halving-cascade/README.md, section 5).
// Exact run-length simulation: the tape is two stacks of items, an item being one cell or a run (ab)^n of a 2-cell
// word.  The head faces the top of the stack in its direction of motion.  A run is crossed in one go when a rule
// "state s crosses k copies (k = 1 or 2) and leaves in state s" has been checked by direct simulation of those cells.
// Everything else is single machine steps.  Step counts are exact (128-bit).
// Logged events (the stages of the halt chain): S1, S2, S3, V4 (F enters a run of three 0s from the left: the safe
// arrival at a wall), HALT.
// usage: hunt MACHINE MAX_STEPS_LOG10 [plain]     state in $LR_CKPT/state.txt (longrun contract), events in events.txt
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
typedef unsigned __int128 u128;
typedef unsigned long long u64;
struct Item { int a, b; u64 n; };            // n == 0: single cell a.  else run (a b)^n, read left to right
static int wr[6][2], mv[6][2], nx[6][2];
static vector<Item> S[2];                    // S[0] left of head (top = nearest), S[1] right of head
static int st = 0, dir = 1; static u128 steps = 0; static u64 macro = 0;
static string events;
static int SC = 2, SF = 5;   // the state that turns at visit 1 and the state that turns back on a 1 (C and F in Y and Z; D and A in X)
static string dec(u128 x) { if (!x) return "0"; string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; } return string(s.rbegin(), s.rend()); }
static void pushcell(int d, int c) {
  vector<Item> &T = S[d];
  if (!T.empty() && T.back().n == 0) {
    int o = T.back().a; T.pop_back();
    int a = d == 0 ? o : c, b = d == 0 ? c : o;
    if (!T.empty() && T.back().n && T.back().a == a && T.back().b == b) T.back().n++;
    else T.push_back({a, b, 1});
  } else T.push_back({c, 0, 0});
}
static void pushrun(int d, int a, int b, u64 n) {
  vector<Item> &T = S[d];
  if (!T.empty() && T.back().n && T.back().a == a && T.back().b == b) T.back().n += n; else T.push_back({a, b, n});
}
static int popcell(int d) {
  vector<Item> &T = S[d];
  if (T.empty()) return 0;
  Item it = T.back(); T.pop_back();
  if (it.n == 0) return it.a;
  int near = d == 0 ? it.b : it.a, far = d == 0 ? it.a : it.b;
  T.push_back({far, 0, 0});
  if (it.n > 1) T.push_back({it.b, it.a, it.n - 1});
  return near;
}
// j-th cell (0 = nearest) of the right stack, -1 past its end
static int peekr(int j) {
  for (int i = (int)S[1].size() - 1; i >= 0; i--) {
    const Item &it = S[1][i];
    if (it.n == 0) { if (j == 0) return it.a; j--; }
    else { if ((u128)j < (u128)2 * it.n) return j % 2 ? it.b : it.a; j -= 2 * it.n; }   // j small, it.n small when reached
  }
  return -1;
}
struct Rule { int known, ok, oa, ob; u64 cost; };
static Rule rules[6][2][4][3];
static Rule &rule(int s, int d, int a, int b, int k) {
  Rule &r = rules[s][d][a * 2 + b][k];
  if (r.known) return r;
  r.known = 1; r.ok = 0;
  int w[4], L = 2 * k; for (int i = 0; i < L; i++) w[i] = i % 2 ? b : a;
  int p = d == 1 ? 0 : L - 1, q = s; u64 c = 0;
  while (c < 1000) {
    if (nx[q][w[p]] < 0) return r;
    int rd = w[p]; w[p] = wr[q][rd]; p += mv[q][rd]; q = nx[q][rd]; c++;
    if (p < 0 || p >= L) break;
  }
  if (c >= 1000) return r;
  if ((d == 1 && p != L) || (d == 0 && p != -1) || q != s) return r;
  if (k == 2 && (w[0] != w[2] || w[1] != w[3])) return r;
  r.ok = 1; r.oa = w[0]; r.ob = w[1]; r.cost = c; return r;
}
static void event(const char *k) {
  char buf[64]; string ctx;
  for (int j = 0; j < 8; j++) { int c = peekr(j); if (c < 0) break; ctx += char('0' + c); }
  events += string(k) + " step=" + dec(steps + 1) + " state=" + char('A' + st) + " ahead=" + ctx + "\n"; (void)buf;
}
static string ckdir;
static void save(bool halted) {
  string tmp = ckdir + "/state.txt.tmp", fin = ckdir + "/state.txt";
  FILE *f = fopen(tmp.c_str(), "w");
  fprintf(f, "%s %d %d %llu %d\n", dec(steps).c_str(), st, dir, macro, halted ? 1 : 0);
  for (int d = 0; d < 2; d++) { fprintf(f, "%zu\n", S[d].size()); for (auto &it : S[d]) fprintf(f, "%d %d %llu\n", it.a, it.b, it.n); }
  fprintf(f, "END\n"); fclose(f); rename(tmp.c_str(), fin.c_str());
  tmp = ckdir + "/events.txt.tmp"; fin = ckdir + "/events.txt";
  f = fopen(tmp.c_str(), "w"); fputs(events.c_str(), f); fclose(f); rename(tmp.c_str(), fin.c_str());
  u128 cells = 0; for (int d = 0; d < 2; d++) for (auto &it : S[d]) cells += it.n ? 2 * it.n : 1;
  int ne = 0, n3 = 0; for (size_t i = 0; i < events.size(); i++) if (events[i] == '\n') ne++;
  for (size_t i = 0; i + 1 < events.size(); i++) if (events[i] == 'S' && events[i + 1] == '3') n3++;
  tmp = ckdir + "/PROGRESS.tmp"; fin = ckdir + "/PROGRESS";
  f = fopen(tmp.c_str(), "w");
  fprintf(f, "steps=%s macro=%llu cells=%s items=%zu events=%d S3=%d%s\n", dec(steps).c_str(), macro, dec(cells).c_str(), S[0].size() + S[1].size(), ne, n3, halted ? " HALTED" : "");
  fclose(f); rename(tmp.c_str(), fin.c_str());
}
static bool load() {
  FILE *f = fopen((ckdir + "/state.txt").c_str(), "r"); if (!f) return false;
  char sb[64]; int h; if (fscanf(f, "%63s %d %d %llu %d", sb, &st, &dir, &macro, &h) != 5) exit(5);
  steps = 0; for (char *p = sb; *p; p++) steps = steps * 10 + (*p - '0');
  for (int d = 0; d < 2; d++) { size_t n; if (fscanf(f, "%zu", &n) != 1) exit(5); S[d].resize(n); for (auto &it : S[d]) if (fscanf(f, "%d %d %llu", &it.a, &it.b, &it.n) != 3) exit(5); }
  char e[8]; if (fscanf(f, "%7s", e) != 1 || strcmp(e, "END")) exit(5);
  fclose(f);
  f = fopen((ckdir + "/events.txt").c_str(), "r"); if (f) { int c; while ((c = fgetc(f)) != EOF) events += (char)c; fclose(f); }
  if (h) { printf("already halted\n"); exit(0); }
  return true;
}
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: hunt MACHINE MAX_STEPS_LOG10 [plain]\n"); return 2; }
  const char *m = argv[1]; double lim = atof(argv[2]); bool plain = argc > 3;
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    const char *p = m + s * 7 + r * 3;
    if (p[2] == '-') { nx[s][r] = -1; continue; }
    wr[s][r] = p[0] - '0'; mv[s][r] = p[1] == 'R' ? 1 : -1; nx[s][r] = p[2] - 'A';
  }
  if (!strcmp(m, "1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF")) { SC = 3; SF = 0; }
  const char *ck = getenv("LR_CKPT"); ckdir = ck ? ck : ".";
  const char *dl = getenv("LR_DEADLINE"); double deadline = dl ? atof(dl) : 0;
  load();
  u128 maxsteps = 1; for (int i = 0; i < (int)lim; i++) maxsteps *= 10;
  time_t last = time(0); u64 it = 0;
  while (steps < maxsteps) {
    if ((++it & 0xFFFFF) == 0) {
      time_t now = time(0);
      if (now - last >= 240 || (deadline && now > deadline - 90)) { save(false); last = now; if (deadline && now > deadline - 90) return 10; }
    }
    vector<Item> &T = S[dir == 1 ? 1 : 0];
    if (!plain && !T.empty() && T.back().n) {
      Item top = T.back(); bool done = false;
      for (int k = 1; k <= 2 && !done; k++) {
        if (top.n < (u64)k) break;
        Rule &r = rule(st, dir == 1 ? 1 : 0, top.a, top.b, k);
        if (!r.ok) continue;
        u64 mu = top.n / k, used = mu * k;
        if (top.n == used) T.pop_back(); else T.back().n = top.n - used;
        pushrun(dir == 1 ? 0 : 1, r.oa, r.ob, used);
        steps += (u128)mu * r.cost; macro++; done = true;
      }
      if (done) continue;
    }
    int d01 = dir == 1 ? 1 : 0;
    int c = popcell(d01);
    if (nx[st][c] < 0) { S[d01].push_back({c, 0, 0}); events += "HALT step=" + dec(steps + 1) + " state=" + char('A' + st) + "\n"; save(true); printf("HALT %s\n", dec(steps + 1).c_str()); return 0; }
    int nd = mv[st][c];
    if (dir == 1 && c == 1 && nd == -1) {
      int a0 = peekr(0), a1 = peekr(1), a2 = peekr(2), a3 = peekr(3);
      if (a3 >= 0) {
        if (st == SC && a0 == 0 && a1 == 0) event("S1");
        if (st == SF && a0 == 1 && a1 == 1 && a2 == 0 && a3 == 0) event("S2");
        if (st == SF && a0 == 0 && a1 == 0) event("S3");
      }
    }
    if (dir == 1 && c == 0 && st == SF && nd == 1 && peekr(0) == 0 && peekr(1) == 0 && peekr(2) == 1) event("V4");
    pushcell(nd == 1 ? 0 : 1, wr[st][c]);
    st = nx[st][c]; dir = nd; steps++;
  }
  save(false); printf("reached %s steps, no halt\n", dec(steps).c_str());
  return 0;
}
