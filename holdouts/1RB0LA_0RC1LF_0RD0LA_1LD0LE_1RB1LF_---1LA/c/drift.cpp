// The left list of 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA under the repeating signal, one block at a time: each
// block filters the whole row of h moves, stored as the numbers of s between them, before the next block is looked at.
// A block 5, 6 or 2 3 passes well separated h by the rule proved in lean/Drift.lean; every other situation is worked
// out move by move with the general rules.  About 1,000 times faster than signal.cpp, without step counts.
//
//   g++ -O2 -std=c++17 -o drift drift.cpp && ./drift 1000        1,000 periods of 5,120 rounds, about 15 s
//   ./drift 0 2048      stop after 2,048 words of 32 rounds; the last line is that of `signal 2048 list`
//   ./drift 5000 800076 dense   also weighs the row in front of every block: 2 for each h, k for each `add k`, -1 for each
//                       s (lean/Balance.lean).  Counts the stretches of weight 3 or more by their weight; about 5 minutes.  And the share of h that find a block
//                       in state 5, 6 or 2 3, for well separated h (lean/Cancel.lean: 1/3 each for random blocks)
// Prints when the leftmost block halts the machine or lets it run left for ever; at the end, the number of h that
// reached the leftmost block, and the groups of them (at most three s between neighbours) by size.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
typedef std::string S;  // blocks, nearest first, or moves: 0 is s, 1 is h, 2 + k adds k to a block
typedef long long ll;
struct Halt {};
struct RunsLeft {};
static S blk(int b) { return S(1, (char)b); }

// ---- the general rules, as in signal.cpp
static void mv(int a, const S &W, S &out, S &X, bool tip);
static void walk(int z, int r, S X, S &out, S &Y, bool tip) {
  for (; z >= 2; z -= 2) { S Z; mv(1, X, out, Z, tip); X = Z; }
  if (!z) Y = blk(3 + r) + X; else Y = blk(r) + blk(3) + X;
}
static void erase(int r, int b, const S &M, S &out, S &X, bool tip) {
  if (tip && M.empty()) {
    if (b == 1) X = blk(1 + r);
    else if (b == 2) X = blk(r) + blk(1);
    else if (b == 3) X = blk(4 + r);
    else if (b == 4) X = blk(r) + blk(4);
    else { S Z; mv(0, blk(3), out, Z, tip); walk(b - 5, r, Z, out, X, tip); }
    return;
  }
  S Y;
  if (b == 1) mv(2 + 1 + r, M, out, X, tip);
  else if (b == 2) { mv(2 + 1, M, out, Y, tip); X = blk(r) + Y; }
  else { mv(0, M, out, Y, tip); walk(b - 3, r, Y, out, X, tip); }
}
static void mv(int a, const S &W, S &out, S &X, bool tip) {
  if (W.empty()) { if (tip) throw RunsLeft(); out += (char)a; X = W; return; }
  if (a >= 2) { X = W; X[0] += a - 2; return; }
  int b = W[0]; S M = W.substr(1);
  if (a == 0) {
    if (b == 1) throw Halt();
    if (b == 2) mv(1, M, out, X, tip); else erase(2, b - 2, M, out, X, tip);
  } else erase(3, b, M, out, X, tip);
}
static void word(const S &w, const S &W, S &out, S &X) {
  X = W;
  for (char a : w) { S Y; mv(a, X, out, Y, false); X = Y; }
}

// ---- the usual states 5, 6 and 2 3 of a block, numbered 0, 1, 2
static const S STATE[3] = {"\5", "\6", S("\2\3")};
static const int ARRIVE[6] = {0, 0, 1, 2, 2, 1};  // state after an even or odd number of s
static const int AFTER[3] = {1, 1, 0};            // state after an h and TAKES more s; the h comes out one s later
static const int TAKES[3] = {0, 1, 2};
// X as a row of usual states (for the left end: followed by the leftmost block 3)
static bool usual(const S &X, std::vector<int> &v, bool tip) {
  v.clear(); size_t e = X.size();
  if (tip) { if (!e || X[e - 1] != 3) return false; e--; }
  for (size_t i = 0; i < e;) {
    if (X[i] == 5) { v.push_back(0); i++; } else if (X[i] == 6) { v.push_back(1); i++; }
    else if (i + 1 < e && X[i] == 2 && X[i + 1] == 3) { v.push_back(2); i += 2; } else return false;
  }
  return true;
}
// a block still to be run, from the point of the row after `used` of the s in front of token i
struct Todo { S W; ll i, used; bool tip; };
static const int END = 255;
int main(int c, char **v) {
  ll periods = c > 1 ? atoll(v[1]) : 100, K = c > 2 ? atoll(v[2]) : 76 + 160 * periods;  // words of 32 rounds
  // the list at round 80 and the signal
  const S Phi("\0\0\0\1\0\1", 6); S L("\6\6\6\3\3\4\6\6\5\3"), out, X, w, W32;
  for (int r = 0; r < 80; r++) for (char a : Phi) { S Y; mv(a, L, out, Y, true); L = Y; }
  for (int i = 0; i < 32; i++) W32 += Phi;
  word(W32, L.substr(0, 41), w, X); S s = X.substr(41); std::vector<S> sig;
  for (int k = 0; k < 236; k++) { sig.push_back(w); S o, Y; word(w, s, o, Y); w = o; s = Y; }
  if (w != sig[76]) { puts("the signal does not repeat"); return 1; }
  // the row: gap[i] moves s, then token i (0 is h, k adds k to a block)
  std::vector<int32_t> gap; std::vector<uint8_t> tok; int run = 0;
  for (ll k = 0; k < K; k++) for (char a : sig[k < 236 ? k : 76 + (k - 76) % 160]) {
    if (!a) { run++; continue; }
    gap.push_back(run); tok.push_back(a == 1 ? 0 : a - 2); run = 0;
  }
  ll n = gap.size(), sent = std::count(tok.begin(), tok.end(), 0); gap.push_back(run); tok.push_back(END);
  // blocks still to be run, the nearest on top; a block that comes apart puts its new neighbours on top, so the
  // blocks finish in the order of the list
  std::vector<Todo> todo; S A = L.substr(41), fin;
  todo.push_back({A.substr(A.size() - 1), 0, 0, true});
  for (ll i = (ll)A.size() - 2; i >= 0; i--) todo.push_back({A.substr(i, 1), 0, 0, false});
  std::vector<int> at; ll arrived = 0, since = 1 << 30, close = 0; std::map<std::pair<int, ll>, ll> groups;
  auto group_ends = [&]() { if (close > 1) { int b = 0; while ((2ll << b) <= arrived) b++; groups[{b, close}]++; } close = 0; };
  bool ended = false;
  const bool dense = c > 3; int depth = 0; std::map<std::pair<int, int>, std::map<int, ll>> peaks;  // see `dense`
  static ll found[40][3]; int band = 0;     // states found by h, by the number of blocks passed
  std::map<int, ll> tipPeaks; ll tx = 0, ttop = 0;
  auto tipS = [&](ll k) { if (k >= tx) { if (ttop > 2) tipPeaks[ttop]++; tx = ttop = 0; } else tx -= k; };
  auto weigh = [&]() {                     // the row after `depth` blocks: how often a stretch of it reaches which weight
    int b = 0; while ((2 << b) <= depth) b++;
    ll x = 0, top = 0;
    for (ll i = 0; i <= n; i++) {
      if (gap[i] >= x || tok[i] == END) { if (top > 2) peaks[{b, 0}][top]++; x = top = 0; } else x -= gap[i];
      if (tok[i] == END) break;
      x += tok[i] ? tok[i] : 2; top = std::max(top, x);
    }
    peaks[{b, 1}][0] += n;
  };
  while (!ended && !todo.empty()) {
    if (dense) { weigh(); depth++; band = 0; while ((2 << band) <= depth) band++; }
    Todo d = todo.back(); todo.pop_back(); S W = d.W; ll i = d.i, rem = gap[i] - d.used;
    if (d.tip) {                             // the leftmost block, always a 3 between two events
      for (;;) {
        if (usual(W, at, true)) {
          if (!at.empty()) {                 // new blocks: they filter the rest of the row first
            ll used = gap[i] - rem; todo.push_back({blk(3), i, used, true});
            for (ll q = (ll)at.size() - 1; q >= 0; q--) todo.push_back({STATE[at[q]], i, used, false});
            break;
          }
          since += rem; tipS(rem); rem = 0;             // a 3 ignores s
        }
        int a;
        if (rem > 0) { rem--; a = 0; since++; tipS(1); }
        else {
          if (tok[i] == END) { fin += W; ended = true; break; }
          a = tok[i] ? 2 + tok[i] : 1; tx += tok[i] ? tok[i] : 2; ttop = std::max(ttop, tx); i++; rem = gap[i];
          if (a == 1) { if (since > 3) group_ends(); since = 0; close++; arrived++; }
        }
        S o, Y;
        try { mv(a, W, o, Y, true); }
        catch (Halt) { printf("HALT, at the %lld-th h to reach the leftmost block\n", arrived); return 0; }
        catch (RunsLeft) { printf("RUNS LEFT FOR EVER, at the %lld-th h to reach the leftmost block\n", arrived); return 0; }
        W = Y;
      }
      continue;
    }
    // an ordinary block: read at token i, write at token o, `acc` s written since the last token
    ll o = d.i, acc = d.used; int q = W == STATE[0] ? 0 : W == STATE[1] ? 1 : W == STATE[2] ? 2 : -1;
    for (;;) {
      if (q >= 0) {
        int32_t *G = gap.data(); uint8_t *T = tok.data(); ll j = i, p = o;
        for (;;) {                           // the rule of lean/Drift.lean, as long as two s follow each h
          int qa = ARRIVE[q * 2 + (rem & 1)]; int32_t g; if (dense) found[band][qa]++;
          if (T[j] != 0 || (g = G[j + 1]) < 2) { q = qa; acc += rem; rem = 0; break; }
          G[p] = acc + rem + 1; T[p] = 0; p++; acc = 0; rem = g - TAKES[qa]; q = AFTER[qa]; j++;
        }
        i = j; o = p; W = STATE[q]; q = -1;
        if (tok[i] == END) { gap[o] = acc; tok[o] = END; n = o; fin += W; break; }
      }
      bool stop = false;
      for (;;) {                             // move by move until the block is in a usual state again
        int a;
        if (rem > 0) { rem--; a = 0; }
        else { if (tok[i] == END) { stop = true; break; } a = tok[i] ? 2 + tok[i] : 1; i++; rem = gap[i]; }
        S u, Y; mv(a, W, u, Y, false); W = Y;
        for (char b : u) {
          if (b == 0) { acc++; continue; }
          if (o >= i) { const int M = 16; gap.insert(gap.begin() + i, M, 0); tok.insert(tok.begin() + i, M, 0); i += M; n += M; }
          gap[o] = acc; tok[o] = b == 1 ? 0 : b - 2; o++; acc = 0;
        }
        if (W.empty()) {                     // the block is gone: the rest of the row passes
          acc += rem; for (; tok[i] != END; i++, o++) { int32_t g = gap[i + 1]; gap[o] = acc; tok[o] = tok[i]; acc = g; }
          stop = true; break;
        }
        if (usual(W, at, false)) {
          for (ll z = (ll)at.size() - 1; z > 0; z--) todo.push_back({STATE[at[z]], o, acc, false});
          q = at[0]; break;
        }
      }
      if (stop) { gap[o] = acc; tok[o] = END; n = o; fin += W; break; }
    }
    if ((ll)gap.size() > n + 100000) { gap.resize(n + 1); tok.resize(n + 1); }
  }
  group_ends();
  for (auto &x : peaks) {
    if (x.first.second) { printf(" h and additions: %lld\n", x.second[0]); continue; }
    printf("blocks from %d on, stretches by weight:", 1 << x.first.first);
    for (auto &y : x.second) printf(" %d: %lld", y.first, y.second);
  }
  for (int b = 0; b < 40; b++) if (ll t = found[b][0] + found[b][1] + found[b][2])
    printf("blocks from %d on, share found as 5, 6, 2 3: %.5f %.5f %.5f\n", 1 << b, found[b][0] / (double)t, found[b][1] / (double)t, found[b][2] / (double)t);
  if (dense) { tipS(1 << 30); printf("leftmost block, stretches by weight:"); for (auto &y : tipPeaks) printf(" %d: %lld", y.first, y.second); puts(""); }
  printf("round %lld, no end: %lld h sent, %lld reached the leftmost block\n", 80 + 32 * K, sent, arrived);
  for (auto &x : groups) printf("  groups of %lld h among arrivals from %lld on: %lld\n", x.first.second, 1ll << x.first.first, x.second);
  unsigned long H = 0; for (char b : fin) H = H * 1000003 + b;
  printf("list of %zu blocks, hash %lx\n", fin.size(), H);
}
