// 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- as one letter-by-letter map Omega on right words.
//
// A round starts with the tape  0^inf 1 [B>] W 0^inf  (one block (0,1) left of the head) and ends when the machine is back
// in that shape with a new word Omega(W). So the run from blank tape is W, Omega(W), Omega^2(W), ... with W blank, and
// it halts if and only if some round writes the symbol H ("B reads 011").
// Omega is a transducer whose states are finite products of level states, built on demand and memoised:
//   F(a, d): a fresh block (a, 1) on top of the open run; N(s, d): the open run itself with (01)^s after it;
//   comp(l, r): r reads the word first, l reads what r writes. Reading 000 with a >= 2 turns F(a) into comp(F(a-3), MU).
// d is the length of the open run minus the zeros already written; zeros are written as soon as they are certain.
// Symbol X marks a shape without a rule (never seen).
//
//   omega words N P               the first P bits of the word after each of N rounds
//   omega forget N P              run N rounds, forget all but P bits, go on with what is still known until it repeats
//   omega cut N I J               cut bits I to J-1 out of the word after N rounds; print the word, report the round of the halt
//   omega splice N P C SEED MAX T many cuts between equal C-bit windows (first cut below MAX), P bits kept, T seconds
//   omega direct S < word         plain simulation of the machine from  1 [B>] word  for at most S steps
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
#include <unistd.h>
typedef unsigned long long u64; typedef unsigned u32; using std::string;
enum Kind { ID, F, N, COMP, HALT, NORULE };
struct Node { Kind kind; bool alone; int d; unsigned char p, pl; u32 a, b, nx[2], out[2]; };  // p: the pl bits read and not yet used
static const u32 NO = ~0u, H = 1, X = 2;
static std::vector<Node> A; static std::vector<string> S; static std::unordered_map<string, u32> strId; static std::unordered_map<u64, u32> compId;
static std::map<std::tuple<int, int, int, int, u32>, u32> leafId; static u32 MU, KA; static string MUout, KAout;
static u32 str(const string &s) { auto it = strId.find(s); if (it != strId.end()) return it->second; S.push_back(s); return strId[s] = S.size() - 1; }
static u32 node(Node n) { n.nx[0] = n.nx[1] = NO; A.push_back(n); return A.size() - 1; }
static void reset() { A.clear(); S.clear(); strId.clear(); compId.clear(); leafId.clear(); MU = KA = NO; for (Kind k : {ID, HALT, NORULE}) { Node n{}; n.kind = k; node(n); } }
static bool dead(u32 n) { return A[n].kind >= HALT; }
static u32 leaf(Kind k, u32 a, int d, bool alone = false, int p = 0, int pl = 0) { auto key = std::make_tuple(k * 2 + alone, d, p, pl, a); auto it = leafId.find(key); if (it != leafId.end()) return it->second;
  Node n{}; n.kind = k; n.alone = alone; n.d = d; n.p = p; n.pl = pl; n.a = a; return leafId[key] = node(n); }
static u32 comp(u32 l, u32 r) { if (!l) return r; if (!r || dead(l)) return l; u64 key = (u64)l << 32 | r; auto it = compId.find(key); if (it != compId.end()) return it->second;
  Node n{}; n.kind = COMP; n.a = l; n.b = r; return compId[key] = node(n); }
static void feed(u32 &n, char c, string &o);
static void feeds(u32 &n, const string &s, string &o) { for (char c : s) { feed(n, c, o); if (dead(n)) return; } }
// the open run ends with at least d + 2 + (this bound) zeros written, whatever comes
static void sureF(u32 a, int &d, string &o) { int lo = -2 - ((int)(a / 3) * 2 - (a % 3 ? 0 : 1)); for (; d > lo; d--) o += '0'; }
static void sureN(int &d, string &o) { for (; d > 0; d--) o += '0'; }
static void sure(bool f, u32 a, int &d, string &o) { if (f) sureF(a, d, o); else sureN(d, o); }
static void step(const Node x, int bit, string &o, u32 &res) {
  if (x.kind == COMP) { u32 r = x.b, l = x.a; string t; feed(r, '0' + bit, t); feeds(l, t, o); res = comp(l, r); return; }
  int p = x.p * 2 + bit, pl = x.pl + 1, d = x.d; u32 a = x.a; bool f = x.kind == F;
  auto close = [&](int less, const string &tail) { int z = d + 1 - less; if (z < 0) { o += 'X'; res = X; return; } o += string(z, '0') + '1' + tail; res = ID; };
  if (pl == 2 && p == 2) { if (f) sureF(a + 1, d, o); res = leaf(x.kind, a + 1, d, x.alone); return; }                              // 10
  if (pl == 2 && p == 3) {                                                                                                           // 11
    if (f) { d++; sure(a, a - 1, d, o); res = a ? leaf(F, a - 1, d) : leaf(N, 0, d); feeds(res, a ? "101" : "0101", o); return; }
    string t; for (u32 i = 0; i <= a; i++) t += "01"; close(0, t); return; }
  if (pl < 3) { res = leaf(x.kind, a, d, x.alone, p, pl); return; }
  if (p == 1) { if (f) sureF(a + 1, d, o); res = leaf(x.kind, a + 1, d, x.alone); feed(res, '1', o); return; }                       // 001
  if (p == 3) { o += 'H'; res = H; return; }                                                                                         // 011
  if (p == 2) {                                                                                                                      // 010
    if (!f) { if (a) { o += 'X'; res = X; return; } sureF(0, d, o); res = leaf(F, 0, d); return; }
    d++; sure(a, a - 1, d, o); if (KA == NO) { int e = -1; sureF(0, e, KAout = ""); KA = leaf(F, 0, e); }
    u32 l; if (a) l = leaf(F, a - 1, d); else { l = leaf(N, 0, d); feed(l, '0', o); }
    string t = KAout; u32 k = KA; feeds(l, t, o); res = comp(l, k); return; }
  if (f && a >= 2) { d += 2; sure(a > 2, a - 3, d, o);                                                                               // 000
    if (MU == NO) { int e = 1; string t; sureF(0, e, t); u32 m = leaf(F, 0, e); feed(m, '1', t); MU = m; MUout = t; }
    u32 l; if (a > 2) l = leaf(F, a - 3, d); else { l = leaf(N, 0, d); feed(l, '0', o); }
    string t = MUout; u32 m = MU; feeds(l, t, o); res = comp(l, m); return; }
  if (f && a == 1) { d++; close(0, "0101011"); return; }
  if (f) { if (x.alone) { res = leaf(F, 0, d, true); feeds(res, "1111", o); } else close(0, "010111"); return; }
  if (a == 0) { close(1, "1111"); return; }
  if (a > 1) { o += 'X'; res = X; return; }
  d++; sureN(d, o); res = leaf(N, 0, d); feeds(res, "1111", o); }
static void feed(u32 &n, char c, string &o) { if (n == ID) { o += c; return; } if (dead(n)) return; if (c == 'H' || c == 'X') { o += c; n = c == 'H' ? H : X; return; }
  int b = c - '0'; if (A[n].nx[b] == NO) { string t; u32 r = 0; step(A[n], b, t, r); u32 s = str(t); A[n].nx[b] = r; A[n].out[b] = s; }
  o += S[A[n].out[b]]; n = A[n].nx[b]; }
// one round; blank: the word is followed by blank tape (otherwise by unknown cells, and only what is certain comes back)
static string round(const string &W, bool blank) { if (A.size() > 2000000) reset(); u32 g = leaf(F, 0, -2, true); string o = "0"; feeds(g, W, o); if (!blank) return o;
  size_t lim = o.size() + 4 * W.size() + 4000, k = 0; while (o.size() < lim && k++ < 100 * lim && !dead(g)) feed(g, '0', o);
  o.resize(o.find_last_not_of('0') + 1); return o; }
static size_t bad(const string &W) { return W.find_first_of("HX"); }
static string after(int n) { string W; while (n--) W = round(W, true); return W; }
static int direct(u64 lim) { string w; std::cin >> w; const char *tm[6] = {"1RB1LE", "0RC0RA", "0RD1RF", "1LD1LA", "0LA0LE", "0LB---"}; std::vector<char> t(40000000, 0); size_t h = t.size() / 2, s = 1; t[h - 1] = 1;
  for (size_t i = 0; i < w.size(); i++) t[h + i] = w[i] - '0';
  for (u64 n = 0; n < lim; n++) { const char *r = tm[s] + 3 * t[h]; if (r[0] == '-') { printf("halts after %llu steps\n", n); return 0; } t[h] = r[0] - '0'; h += r[1] == 'R' ? 1 : -1; s = r[2] - 'A'; if (h < 2 || h > t.size() - 2) return 1; }
  printf("no halt in %llu steps\n", lim); return 0; }
int main(int c, char **v) {
  if (c < 3) return 2;
  string m = v[1]; int n = atoi(v[2]);
  if (m == "direct") return direct(strtoull(v[2], 0, 10));
  rlimit rl; getrlimit(RLIMIT_STACK, &rl); if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur != rl.rlim_max) { rl.rlim_cur = rl.rlim_max; setrlimit(RLIMIT_STACK, &rl); execv("/proc/self/exe", v); }  // deep recursion
  reset();
  if (m == "words" && c > 3) { size_t P = atoi(v[3]); string W; for (int i = 1; i <= n; i++) { W = round(W, true); string s = W.substr(0, P); s.resize(P, '0'); printf("%d %s\n", i, s.c_str()); } return 0; }
  if (m == "forget" && c > 3) { string W = after(n); printf("round %d: %zu bits; ", n, W.size()); W.resize(atoi(v[3]), '0'); std::map<string, int> seen; std::vector<size_t> len;
    for (int i = 0;; i++) { if (bad(W) != string::npos) { printf("%c after %d rounds\n", W[bad(W)], i); return 0; }
      auto it = seen.find(W); if (it != seen.end()) { size_t lo = ~0ull, hi = 0; for (int j = it->second; j < i; j++) lo = std::min(lo, len[j]), hi = std::max(hi, len[j]);
        printf("the first %s bits are used up after %d rounds: from then on %zu to %zu bits are known, with period %d\n", v[3], it->second, lo, hi, i - it->second); return 0; }
      seen[W] = i; len.push_back(W.size()); W = round(W, false); } }
  if (m == "cut" && c > 4) { string W = after(n); W = W.substr(0, atoi(v[3])) + W.substr(atoi(v[4])); puts(W.c_str());
    for (int r = 1; r <= 500; r++) { W = round(W, true); if (bad(W) != string::npos) { fprintf(stderr, "%c in round %d\n", W[bad(W)], r); return 0; } } fprintf(stderr, "no halt in 500 rounds\n"); return 0; }
  if (m == "splice" && c > 7) { size_t P = atoi(v[3]), C = atoi(v[4]); std::mt19937_64 rg(atoi(v[5])); size_t mx = atoi(v[6]); double tl = atof(v[7]); auto t0 = std::chrono::steady_clock::now(); string W = after(n);
    std::unordered_map<string, std::vector<int>> at; for (size_t i = 0; i + C <= W.size(); i++) at[W.substr(i, C)].push_back(i);
    std::set<std::pair<int, int>> cuts; std::set<string> kinds; u64 rounds = 0, halts = 0, x = 0, tries = 0;
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < tl && tries++ < 100000000) { size_t i = rg() % std::min(mx, W.size() - C); auto &q = at[W.substr(i, C)]; int j = q[rg() % q.size()];
      if ((size_t)j == i || !cuts.insert({(int)i, j}).second) continue;
      string U = (W.substr(0, i) + W.substr(j)).substr(0, P); if (U == W.substr(0, P)) continue;
      while (U.size() >= 100) { U = round(U, false); rounds++; size_t h = bad(U); if (h != string::npos) { if (U[h] == 'X') x++; else { if (!halts++) printf("first: cut %d %zu %d\n", n, i, j); kinds.insert(U.substr(0, h)); } break; } if (U.size() > P) U.resize(P); } }
    printf("windows of %zu bits: %zu cuts, %llu rounds, %llu halts (%zu different last words), %llu without a rule\n", C, cuts.size(), rounds, halts, kinds.size(), x); return 0; }
  return 2; }
