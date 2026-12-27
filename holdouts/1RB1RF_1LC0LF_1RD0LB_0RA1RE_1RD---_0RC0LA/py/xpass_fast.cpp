// Fast run of `tpass` (lean/Start.lean) from `startA` or `startE`: the group pass of the table U89727 (lean/Union.lean)
// with excursions and overflows, for the four machines of lean/Link.lean at once.
//   g++ -O2 -o xpass_fast xpass_fast.cpp && ./xpass_fast A|E PASSES [-dump K] [-tok] [-at T1,T2,...]
//   ./xpass_fast -frames < FILE   (token moves; each line `CAP Y M p q n ...` is a frame with M runs of groups p.q^n,
//   farthest first, and old tape Y (`-` if blank); prints how many passes until the next overflow, or >CAP)
//   ./xpass_fast A|E -chain E0 E1   (token moves; the race at an epoch start: from pass E0 to E1, at every pass that opens
//   more of the old tape, the run with the old tape cut where it is now opened must not overflow before the real run
//   opens more; prints the number of such links, the failures and the smallest ratio of the two times)
// With -tok the end moves are those of `spass` (lean/Scan.lean): four token rules instead of the list of families.
// Prints the overflows, the step count (estimate: 4.74 steps per cell of the carried groups, good to 1%), the last frame
// and how often each end move was used; exit code 1 and the word UNDEFINED at a move that is not in the list.
// py/xpass_fast_check.py compares it with py/xpass.py pass by pass.
// Groups p.q in runs of equal groups; the old tape as a stack of converted groups, opened from the front only.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
struct Run { int p; ll q; ll n; };
static vector<Run> gs;                                  // back = nearest the head
struct Old { bool lit; string s; Run g; };
static vector<Old> old_;                                // back = front of the old tape
static string buf; static size_t at = 0;                // the opened front: buf[at..]
static double est = 0; static ll npass = 0, novf = 0, POPS = 0;
static const string Z6 = "010010";
static string cvw(int p, ll q) { string s; for (int i = 0; i < p; i++) s += "01"; if (q % 3) s += "0"; for (ll i = 0; i < q / 3; i++) s += Z6; if (q % 3) s += "010"; return s; }
static bool open_(size_t n) {                           // at least n cells opened, if there are that many
  while (buf.size() - at < n && !old_.empty()) {
    Old &o = old_.back(); POPS++;
    if (o.lit) { buf += o.s; old_.pop_back(); }
    else { buf += cvw(o.g.p, o.g.q); if (--o.g.n == 0) old_.pop_back(); }
  }
  return buf.size() - at >= n;
}
static void addrun(vector<Run> &v, int p, ll q, ll n) { if (!n) return; if (!v.empty() && v.back().p == p && v.back().q == q) v.back().n += n; else v.push_back({p, q, n}); }
static void push(int p, ll q, ll n = 1) { addrun(gs, p, q, n); }
static bool lit(const char *w) { size_t n = strlen(w); if (!open_(n) || buf.compare(at, n, w)) return false; at += n; return true; }
static bool fam(const char *pre, const char *post, ll &k) {
  size_t a = at; if (!lit(pre)) return false;
  k = 0; size_t c = at;
  while (open_(c - at + 6) && !buf.compare(c, 6, Z6)) { c += 6; k++; }
  at = c; if (lit(post)) return true;
  at = a; return false;
}
static bool restblank() { if (!old_.empty()) return false; for (size_t i = at; i < buf.size(); i++) if (buf[i] == '1') return false; return true; }
static void trim() { if (old_.empty()) while (buf.size() > at && buf.back() == '0') buf.pop_back(); }
static int alt() { trim(); if (!old_.empty()) return -1; size_t n = buf.size() - at; if (n % 2) return -1; for (size_t i = 0; i < n; i += 2) if (buf[at + i] != '0' || buf[at + i + 1] != '1') return -1; return n / 2; }
static void front(const string &w) { if (w.size() <= at) { at -= w.size(); buf.replace(at, w.size(), w); } else { buf = w + buf.substr(at); at = 0; } }
static void sety(const string &w) { buf = w; at = 0; old_.clear(); }
static map<string, ll> used;
static bool TOK = false;                                 // -tok: the end moves of lean/Scan.lean (`scan`)
static char cell(size_t i) { return open_(i + 1) ? buf[at + i] : '0'; }   // blank beyond the old tape
static bool tokscan(int p, ll q) {
  if (cell(0) != '0') return false;
  size_t i = 1;
  for (;;) {
    char a = cell(i), b = cell(i + 1);
    if (a == '1' && b == '0') { q++; i += 2; continue; }
    string t = {a, b, cell(i + 2), cell(i + 3)};
    if (t == "0100") { if (q == 0) p += 2; else { push(p, q); p = 2; q = 0; } i += 4; continue; }
    if (t == "0010") { if (q == 0) p += 2; else if (q == 1) { p += 3; q = 0; } else { push(p, q - 1); p = 3; q = 0; } i += 4; continue; }
    string w;
    if (t == "0101") {
      open_(i + 4); at = min(buf.size(), at + i + 4);
      if (q == 0) { for (int k = 0; k < p; k++) w += "01"; } else push(p, q);
      front(w + "0"); return true;
    }
    open_(i); at = min(buf.size(), at + i);
    if (!restblank()) return false;
    if (q == 0) { for (int k = 0; k < p; k++) w += "01"; } else push(p, q);
    sety(w); return true;
  }
}
static bool endC() {
  if (TOK) { used["scanC"]++; return tokscan(2, 0); }                                    // `gs` already holds the core's result
  int j = alt(); ll k;
  if (j >= 0) { int e = j + 1; if (e == 1) sety("0101"); else { push(2, e - 1); sety(""); } used["nC"]++; return true; }
  if (!gs.empty() && lit("000100101")) { front("010101010"); used["f12"]++; return true; }   // the three cells next to the head are 1
#define C_LIT(name, w, P, Q, y) if (lit(w)) { push(P, Q); front(y); used[name]++; return true; }
#define C_FAM(name, pre, body) if (fam(pre, "1", k)) { body; push(2, 1, k); front("0"); used[name]++; return true; }
#define BL(name, cond, body, y) { size_t a = at; if ((cond) && restblank()) { body; sety(y); used[name]++; return true; } at = a; }
  C_LIT("f01", "010101000100101", 2, 2, "0101010")
  C_FAM("f04", "0010010010", push(4, 1))
  C_FAM("f05", "0101010010", push(2, 3))
  C_FAM("f08", "01010100010010010010", (push(2, 2), push(5, 1)))
  BL("f10", lit("0101010001"), push(2, 2), "010101")
  C_FAM("f13", "010101010010", push(2, 4))
  C_FAM("f14", "00010010010010", push(6, 1))
  C_LIT("f16", "01010101000100101", 2, 3, "0101010")
  C_FAM("f17", "0101010100010010010010", (push(2, 3), push(5, 1)))
  BL("f22", fam("0101010010", "01", k), (push(2, 3), push(2, 1), push(2, 1, k)), "")
  BL("f23", fam("01010100010010", "01", k), (push(2, 2), push(5, 1), push(2, 1, k)), "")
  BL("f24", lit("001001"), push(4, 1), "")
  return false;
}
static bool endE(int P) {
  if (TOK) { used["scanE"]++; return P >= 1 && tokscan(P, 2); }
  int j = alt(); ll k;
  if (j >= 0) { int e = j + 1; push(P, e == 1 ? 2 : e + 1); sety(""); used["nE"]++; return true; }
#define E_LIT(name, w, PP, Q, y) if (lit(w)) { push(PP, Q); front(y); used[name]++; return true; }
  E_LIT("f02", "000100101", P, 1, "0101010")
  E_LIT("f03", "010101000100101", P, 4, "0101010")
  C_FAM("f06", "0010010010", (push(P, 2), push(2, 1)))
  E_LIT("f07", "00101", P, 2, "0")
  C_FAM("f09", "00010010010010", (push(P, 1), push(5, 1)))
  C_FAM("f11", "0101010010", push(P, 5))
  C_FAM("f15", "01010100010010010010", (push(P, 4), push(5, 1)))
  BL("f18", lit("0001"), push(P, 1), "010101")
  BL("f19", lit("001001"), (push(P, 2), push(2, 1)), "")
  BL("f20", fam("00010010", "01", k), (push(P, 1), push(5, 1), push(2, 1, k)), "")
  BL("f21", lit("0101010001"), push(P, 4), "010101")
  BL("f25", fam("0010", "01", k), (push(P, 2), push(2, 1), push(2, 1, k)), "")
  BL("f26", fam("0101010010", "01", k), (push(P, 5), push(2, 1), push(2, 1, k)), "")
  return false;
}
static bool isPass(const Run &g) { return g.p >= 1 && g.q >= 2 && g.q % 3 != 1; }
static void show(FILE *f, bool y) {
  fprintf(f, "pass %lld est %.3g ovf %lld | ", npass, est, novf);
  for (auto &g : gs) if (g.p == 2 && g.q == 2) fprintf(f, "W%lld ", g.n); else for (ll i = 0; i < g.n && i < 5; i++) fprintf(f, "%d.%lld ", g.p, g.q);
  fprintf(f, "| %s", buf.substr(at, 60).c_str()); if (y) { fprintf(f, " + "); for (int i = (int)old_.size() - 1; i >= 0; i--) { auto &o = old_[i]; if (o.lit) fprintf(f, "'%s' ", o.s.c_str()); else fprintf(f, "%d.%lld^%lld ", o.g.p, o.g.q, o.g.n); } }
  fprintf(f, "\n");
}
static vector<Run> pre; static bool QUIET = false;
// 1 = done, 0 = undefined
static int pass() {
  if (at > 4096) { buf.erase(0, at); at = 0; }                // only here: endC and endE keep positions in buf
  pre.clear(); double len = 0;
  while (!gs.empty() && isPass(gs.back())) { pre.push_back(gs.back()); len += 2.0 * gs.back().n * (gs.back().p + gs.back().q); gs.pop_back(); }
  est += 4.74 * len + 30;
  if (!gs.empty() && gs.back().p < 2) {
    Run g = gs.back();
    if (gs.size() != 1 || g.n != 1 || g.p != 1 || g.q % 3 != 1) { for (int i = pre.size() - 1; i >= 0; i--) gs.push_back(pre[i]); return 0; }
    novf++; if (QUIET) return 2; printf("OVERFLOW "); { vector<Run> sv = gs; for (int i = pre.size() - 1; i >= 0; i--) gs.push_back(pre[i]); show(stdout, novf < 6); gs = sv; } fflush(stdout);
    if (at < buf.size()) old_.push_back({true, buf.substr(at), {}});
    buf.clear(); at = 0; for (auto &r : pre) old_.push_back({false, "", r});
    gs.clear();
    if (g.q == 1) buf = "00101"; else { gs.push_back({1, 1, 1}); for (ll i = 0; i < (g.q - 4) / 3 + 1; i++) buf += Z6; }
    npass++; return 1;
  }
  int P = 1; bool E = true;
  if (!gs.empty()) {
    Run &g = gs.back(); int p = g.p; ll q = g.q; if (--g.n == 0) gs.pop_back();
    if (q == 1) P = p + 1; else { E = false; push(p + 1, 3); push(2, 1, (q - 4) / 3); }
  }
  if (E && pre.empty()) { npass++; return endE(P); }
  int i = pre.size() - 1;
  if (E) { Run &g = pre[i]; if (g.q % 3 == 0) { push(P, g.p + 3); push(2, 1, g.q / 3 - 1); } else { push(P, g.p + 2); push(2, 1, g.q / 3); } if (--g.n == 0) i--; }
  for (; i >= 0; i--) { Run &g = pre[i];
    ll r = g.q % 3 == 0 ? g.q / 3 - 1 : g.q / 3; ll x = g.q % 3 == 0 ? g.p + 1 : g.p;
    if (!r) push(2, x, g.n); else for (ll t = 0; t < g.n; t++) { push(2, x); push(2, 1, r); } }
  npass++; return endC();
}
static void frames() {
  TOK = true; QUIET = true; static char ys[1 << 20]; ll cap; int m;
  while (scanf("%lld %s %d", &cap, ys, &m) == 3) {
    gs.clear(); old_.clear();
    for (int i = 0; i < m; i++) { int p; ll q, n; if (scanf("%d %lld %lld", &p, &q, &n) != 3) return; gs.push_back({p, q, n}); }
    buf = ys[0] == '-' ? "" : ys; at = 0; npass = 0; novf = 0;
    ll k = 0; int r = 1; while (k < cap) { r = pass(); k++; if (r != 1) break; }
    printf("%s%lld\n", r == 2 ? "" : r == 0 ? "U" : ">", k); fflush(stdout);
  }
}
static int chain(char S, ll e0, ll e1) {
  TOK = true;
  if (S == 'A') { gs = {{1, 3, 1}, {6, 8, 1}, {2, 3, 1}, {5, 1, 1}, {6, 1, 1}}; buf = "010101"; } else { gs = {{1, 3, 1}, {5, 1, 2}}; buf = ""; }
  while (npass < e0) if (!pass()) { puts("UNDEFINED before E0"); return 1; }
  double minr = 1e18, minr3 = 1e18; ll links = 0, fails = 0, undef = 0;
  while (npass < e1 && !old_.empty()) {
    auto g0 = gs; auto b0 = buf; auto a0 = at; ll n0 = npass, v0 = novf; auto u0 = used;
    ll p0 = POPS, p = 0;                                 // the real run, until a pass opens more of the old tape
    while (true) { QUIET = true; int r = pass(); QUIET = false; p++; if (r != 1) { printf("real run undefined or overflow at %lld\n", npass); return 1; } if (POPS != p0) break; }
    auto g1 = gs; auto o1 = old_; auto b1 = buf; auto a1 = at; ll n1 = npass, v1 = novf; auto u1 = used;
    gs = g0; old_.clear(); buf = b0.substr(a0); at = 0; npass = n0; novf = v0; used = u0;   // the cut run
    QUIET = true; ll cap = max(20 * p, (ll)200), k = 0; int r = 1;
    while (k < cap) { r = pass(); k++; if (r != 1) break; }
    QUIET = false;
    if (r == 0) undef++;
    else { double ratio = (double)k / p;
      if (r == 2 && k <= p) { fails++; printf("FAIL at pass %lld: next opening after %lld passes, cut run overflows after %lld\n", n0, p, k); }
      if (ratio < minr) minr = ratio; if (n0 - e0 >= 3 && ratio < minr3) minr3 = ratio; }
    links++;
    gs = g1; old_ = o1; buf = b1; at = a1; npass = n1; novf = v1; used = u1;
  }
  printf("links %lld fails %lld undefined %lld; smallest ratio %.2f, after the first 3 passes %.2f; ended at pass %lld%s\n",
         links, fails, undef, minr, minr3, npass, old_.empty() ? " (old tape used up)" : "");
  return fails || undef ? 1 : 0;
}
int main(int argc, char **argv) {
  if (argc > 4 && !strcmp(argv[2], "-chain")) return chain(argv[1][0], atoll(argv[3]), atoll(argv[4]));
  if (argc > 1 && !strcmp(argv[1], "-frames")) { frames(); return 0; }
  ll N = atof(argv[2]), dump = 0; vector<ll> ats;
  for (int i = 3; i < argc; i++) { if (!strcmp(argv[i], "-tok")) TOK = true; if (!strcmp(argv[i], "-dump") && i + 1 < argc) dump = atoll(argv[i + 1]);
    if (!strcmp(argv[i], "-at") && i + 1 < argc) for (char *p = argv[i + 1]; *p; ) { ats.push_back(strtoll(p, &p, 10)); if (*p == ',') p++; } }
  size_t ai = 0;
  if (argv[1][0] == 'A') { gs = {{1, 3, 1}, {6, 8, 1}, {2, 3, 1}, {5, 1, 1}, {6, 1, 1}}; buf = "010101"; } else { gs = {{1, 3, 1}, {5, 1, 2}}; buf = ""; }
  while (npass < N) { if (dump && npass < dump) { string s; printf("D "); for (int i = (int)gs.size() - 1; i >= 0; i--) for (ll k = 0; k < gs[i].n; k++) printf("%d.%lld ", gs[i].p, gs[i].q); open_(200); printf("| %s\n", buf.substr(at, 200).c_str()); }
    while (ai < ats.size() && ats[ai] == npass) { printf("AT %lld %lld", npass, novf); for (auto &g : gs) printf(" %d %lld %lld", g.p, g.q, g.n); printf(" | %d\n", old_.empty() ? 0 : 1); ai++; }
    if (!pass()) { printf("UNDEFINED "); show(stdout, true); return 1; } }
  show(stdout, false); for (auto &u : used) printf("%s:%lld ", u.first.c_str(), u.second); puts("");
}
