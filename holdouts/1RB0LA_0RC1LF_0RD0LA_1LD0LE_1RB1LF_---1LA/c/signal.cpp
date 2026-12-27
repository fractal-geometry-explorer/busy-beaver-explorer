// The list left of the settled part of 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA, run under the repeating signal
// (proof of the split: lean/Signal.lean).  From round 80 on, 32 rounds at a time: the settled part turns the word of
// 32 rounds into the next word of the signal, and that word goes through the rest of the list block by block.  What a
// block does with a word is worked out once and remembered.  Step counts are exact, as in leftlist.cpp.
//
//   g++ -O2 -std=c++17 -o signal signal.cpp && ./signal 8192     8,192 x 32 rounds, about 20 s
//   ./signal 16384 probe    also looks at the last 40 pieces of the list, move by move: the block next to the leftmost
// 3 each time an h arrives, and what extra groups of 2 or 3 h (0 to 3 s between them) would do there; about 5 min
// Prints, at powers of two, the round, the exact step, and how the h moves arrive at the leftmost block; `close` lines
// show the words that bring two h with no s between them (or an added cell) to the leftmost block.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
typedef std::string S;  // blocks, nearest first, or moves: 0 is s, 1 is h, 2 + k adds k to a block
typedef long long ll;
struct Halt {};
struct RunsLeft {};
static ll cost;
static S blk(int b) { return S(1, (char)b); }

// ---- the rules, on the blocks W; with tip false, moves that leave W on the left are written to `out`
static void mv(int a, const S &W, S &out, S &X, bool tip);
static void walk(int z, int r, S X, S &out, S &Y, bool tip) {
  for (; z >= 2; z -= 2) { cost += 10; S Z; mv(1, X, out, Z, tip); X = Z; }
  if (!z) { cost += 3 * r + 10; Y = blk(3 + r) + X; } else { cost += 3 * r + 11; Y = blk(r) + blk(3) + X; }
}
static void erase(int r, int b, const S &M, S &out, S &X, bool tip) {
  cost += b + 1;
  if (tip && M.empty()) {
    if (b == 1) { cost += 3 * r + 2; X = blk(1 + r); }
    else if (b == 2) { cost += 3 * r + 3; X = blk(r) + blk(1); }
    else if (b == 3) { cost += 3 * r + 18; X = blk(4 + r); }
    else if (b == 4) { cost += 3 * r + 19; X = blk(r) + blk(4); }
    else { cost += 18; S Z; mv(0, blk(3), out, Z, tip); walk(b - 5, r, Z, out, X, tip); }
    return;
  }
  S Y;
  if (b == 1) { cost += 3 * r + 2; mv(2 + 1 + r, M, out, X, tip); }
  else if (b == 2) { cost += 3 * r + 3; mv(2 + 1, M, out, Y, tip); X = blk(r) + Y; }
  else { cost += 2; mv(0, M, out, Y, tip); walk(b - 3, r, Y, out, X, tip); }
}
static void mv(int a, const S &W, S &out, S &X, bool tip) {
  if (W.empty()) { if (tip) throw RunsLeft(); out += (char)a; X = W; return; }
  if (a >= 2) { X = W; X[0] += a - 2; return; }
  int b = W[0]; S M = W.substr(1);
  if (a == 0) {
    if (b == 1) throw Halt();
    if (b == 2) { mv(1, M, out, X, tip); return; }
    cost += 6; erase(2, b - 2, M, out, X, tip); return;
  }
  cost += 9; erase(3, b, M, out, X, tip);
}
static void word(const S &w, const S &W, S &out, S &X, bool tip) {
  X = W; for (char a : w) { S Y; mv(a, X, out, Y, tip); X = Y; }
}

// ---- words and pieces of the list by number, and the table (piece, word) -> (word handed on, new pieces, steps)
struct Res { int out; ll c; int n; int at[6]; int more; };
static std::vector<S> words, pieces; static std::unordered_map<S, int> wi, pi_; static std::vector<std::vector<int>> ext;
static int num(std::vector<S> &v, std::unordered_map<S, int> &m, const S &s) {
  auto r = m.emplace(s, (int)v.size()); if (r.second) v.push_back(s); return r.first->second;
}
static std::vector<int> split(const S &X) {  // single blocks, but 2 3 stays together
  std::vector<int> v;
  for (size_t i = 0; i < X.size();) {
    int l = i + 1 < X.size() && X[i] == 2 && X[i + 1] == 3 ? 2 : 1;
    v.push_back(num(pieces, pi_, X.substr(i, l))); i += l;
  }
  return v;
}
static std::vector<uint64_t> key(1 << 20, ~0ull); static std::vector<Res> val(1 << 20); static size_t used, mask = (1 << 20) - 1;
static size_t slot(uint64_t k) {
  size_t h = (k * 0x9E3779B97F4A7C15ull) >> 20 & mask;
  while (key[h] != ~0ull && key[h] != k) h = (h + 1) & mask;
  return h;
}
static Res get(int p, int w, bool tip) {
  uint64_t k = (uint64_t)p << 41 | (uint64_t)tip << 40 | (uint64_t)w; size_t h = slot(k);
  if (key[h] == k) return val[h];
  S out, X, W = pieces[p], ww = words[w]; cost = 0; word(ww, W, out, X, tip);
  Res r; r.c = cost; r.out = tip ? 0 : num(words, wi, out); r.more = -1;
  std::vector<int> v;                        // the leftmost block always stays a piece of its own
  if (tip) { v = split(X.substr(0, X.size() - 1)); v.push_back(num(pieces, pi_, X.substr(X.size() - 1))); } else v = split(X);
  r.n = v.size();
  if (v.size() > 6) { r.more = ext.size(); ext.push_back(v); } else std::copy(v.begin(), v.end(), r.at);
  if (++used * 2 > key.size()) {
    auto k0 = key; auto v0 = val; size_t n = key.size() * 2;
    key.assign(n, ~0ull); val.assign(n, Res()); mask = n - 1;
    for (size_t i = 0; i < k0.size(); i++) if (k0[i] != ~0ull) { size_t q = slot(k0[i]); key[q] = k0[i]; val[q] = v0[i]; }
    h = slot(k);
  }
  key[h] = k; return val[h] = r;
}
static void show(const S &w) {
  int r = 0;
  for (char b : w) { if (!b) { r++; continue; } if (r) printf("s^%d ", r); r = 0; if (b == 1) printf("h "); else printf("+%d ", b - 2); }
  if (r) printf("s^%d", r);
  puts("");
}

// ---- the probe
static std::map<S, ll> next_block; static ll tried, ended, lost;
static bool settled_list(const S &x) {       // 5, 6 and 2 3, then the leftmost 3
  if (x.size() < 2 || x.back() != 3) return false;
  for (size_t i = 0; i + 1 < x.size();) {
    if (x[i] == 5 || x[i] == 6) i++; else if (x[i] == 2 && x[i + 1] == 3 && i + 2 < x.size()) i += 2; else return false;
  }
  return true;
}
static void probe(S W, const S &w) {
  if (settled_list(W)) for (int g = 0; g < 4; g++) for (int e = -1; e < 4; e++) {
    S t(1, 1), o, X; t += S(g, 0) + blk(1); if (e >= 0) t += S(e, 0) + blk(1);
    t += S(150, 0); tried++;
    try { word(t, W, o, X, true); if (settled_list(X) && X[X.size() - 2] != 5) lost++; } catch (Halt) { ended++; } catch (RunsLeft) { ended++; }
  }
  for (char a : w) {
    if (a == 1) {
      S t = settled_list(W) ? "settled," : "unsettled,";
      if (W.size() > 1) t += " leftmost " + std::to_string((int)W.back()) + " then " + std::to_string((int)W[W.size() - 2]);
      next_block[t]++;
    }
    S o, Y; mv(a, W, o, Y, true); W = Y;
  }
}
int main(int c, char **v) {
  bool probing = c > 2 && S(v[2]) == "probe", listing = c > 2 && S(v[2]) == "list";
  ll N = c > 1 ? atoll(v[1]) : 2048;
  const S Phi("\0\0\0\1\0\1", 6), K("\6\11\3\4\2\3\2\3\3\2\3\6\4\7\5\6"); S L("\6\6\6\3\3\4\6\6\5\3"), out, X;
  ll b[2], steps = 16063, round = 0;         // the four turns outside the left list cost b[0] + b[1] n steps
  for (int k = 0; k < 2; k++) {
    S Y = K + S(2 * k, 3), Z; cost = 0; for (int i = 0; i < 4; i++) { out.clear(); mv(1, Y, out, Z, false); Y = Z; cost += 10; } b[k] = cost;
  }
  b[1] -= b[0];
  for (; round < 80; round++) { cost = 0; out.clear(); word(Phi, L, out, X, true); L = X; steps += cost + b[0] + b[1] * round; }
  // the settled part: P comes back every 32 rounds; words and costs of its stretches, periodic from the 76th on
  S P = L.substr(0, 41), w, s, W32; for (int i = 0; i < 32; i++) W32 += Phi;
  cost = 0; word(W32, P, w, X, false); ll settled = cost;
  if (X.substr(0, 41) != P) { puts("P does not come back"); return 1; }
  s = X.substr(41);
  std::vector<int> sig; std::vector<ll> sc; S w76, s76; ll nm = 0, nh = 0, nb = 0;
  for (int k = 0; k < 236; k++) {
    if (k == 76) { w76 = w; s76 = s; }
    if (k >= 76) { nm += w.size(); nh += std::count(w.begin(), w.end(), 1); nb += s.size(); }
    sig.push_back(num(words, wi, w)); cost = 0; S o, Y; word(w, s, o, Y, false); sc.push_back(cost); w = o; s = Y;
  }
  if (w != w76 || s != s76) { puts("the signal does not repeat"); return 1; }
  printf("signal: period 160 words from the 76th on, %lld moves, %lld of them h, and %lld new blocks\n", nm, nh, nb);
  std::vector<int> cur = split(L.substr(41, L.size() - 42)), nxt; cur.push_back(num(pieces, pi_, L.substr(L.size() - 1)));
  ll next = 1, gap = 1 << 20;
  try {
    for (ll k = 0;; k++) {
      if (k == next || k == N) {
        size_t bl = 0; for (int a : cur) bl += pieces[a].size();
        printf("round %lld step %lld: %zu blocks left of the settled part, %zu different words\n", round, steps, bl, words.size());
        fflush(stdout); next *= 2;
      }
      if (k == N) {
        if (listing) {                       // the list itself, to compare with drift.cpp
          S f; for (int a : cur) f += pieces[a];
          unsigned long H = 0; for (char x : f) H = H * 1000003 + x;
          printf("list of %zu blocks, hash %lx\n", f.size(), H);
        }
        for (auto &x : next_block) printf("h arrives, %s: %lld\n", x.first.c_str(), x.second);
        if (probing) printf("extra groups tried %lld, ended the run %lld, lost the 5 %lld\n", tried, ended, lost);
        break;
      }
      int kk = k < 236 ? k : 76 + (k - 76) % 160, wd = sig[kk]; ll st = settled; settled += sc[kk]; nxt.clear();
      for (size_t i = 0; i < cur.size(); i++) {
        bool tip = i + 1 == cur.size();
        if (probing && k >= 200 && i == (cur.size() > 40 ? cur.size() - 40 : 0)) {
          S W; for (size_t j = i; j < cur.size(); j++) W += pieces[cur[j]];
          probe(W, words[wd]);
        }
        if (tip) {
          const S &q = words[wd]; bool close = false;
          for (char a : q) { if (!a) gap++; else { close |= gap == 0 || a > 1; gap = 0; } }
          if (close && k > 200) { printf("  close, rounds %lld to %lld: ", round, round + 32); show(q); }
        }
        Res r = get(cur[i], wd, tip); st += r.c; wd = r.out;
        const int *a = r.more < 0 ? r.at : ext[r.more].data(); nxt.insert(nxt.end(), a, a + r.n);
      }
      cur.swap(nxt); steps += st;
      for (int i = 0; i < 32; i++) steps += b[0] + b[1] * round++;
    }
  } catch (Halt) { printf("halt in rounds %lld to %lld\n", round, round + 32); }
  catch (RunsLeft) { printf("runs left for ever in rounds %lld to %lld\n", round, round + 32); }
}
