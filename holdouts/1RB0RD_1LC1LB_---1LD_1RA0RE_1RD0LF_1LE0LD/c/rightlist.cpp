/* All right sides that some left tape can make, and automata that group them (README, "The complete list of right sides").
 *   rightlist list CAP               every right side of up to CAP cells at a fresh left cell, from the blank tape, with both values of each new left cell
 *   rightlist group CAP N M LEN H X  group the beginnings of up to N-M cells by what can follow in the next M cells and by the last H gaps (exact up to X, then
 *                                    modulo 4); read the groups as an automaton, try every word of up to LEN cells it accepts for one trip, add the results the
 *                                    automaton refuses, and repeat until nothing new comes or a word halts (such a word need not be reachable)
 *   rightlist trips LEN PART         one trip from every word of LEN cells ending in 1, reachable or not (PART 0 to 3: a quarter of them); counts the trips
 *                                    that make the right side shorter, and those in which the last 1 stands two cells further in with the head in goL
 * A trip runs from one fresh left cell to the next.  Row L: goL, the right side starts at the head.  Row R: goR on an unread cell, the right side starts after it. */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u;
typedef string S;
enum { O = 1000, SIZE = 4000 };
static char t[SIZE];
struct Word { bool L; S w; };
static void trim(S &s) { while (s.size() && s.back() == '0') s.pop_back(); }

/* one trip from w, the new left cell being c; both values of a second new cell are followed.  Returns true if it can halt. */
static bool trip(bool L, const S &w, int c, vector<Word> &out) {
  out.clear();
  if (L && c) { out.push_back({true, "10" + w}); out.push_back({false, "00" + w}); return false; }
  int e = O + w.size(), low = O - 1, p = L ? O : O - 1, hi = e;
  bool left = false;
  memset(t + O - 10, 0, w.size() + 1000);
  for (size_t i = 0; i < w.size(); i++) t[O + i] = w[i] - 48;
  t[O - 1] = L ? 1 : c;
  auto put = [&](bool l, int s) { S r; for (int i = s; i < hi + 4; i++) r += char(48 + t[i]); trim(r); out.push_back({l, r}); };
  while (true) {
    if (p > O + (int)w.size() + 900) { puts("tape too short"); exit(1); }
    hi = max(hi, p + 4);
    if (left) {
      if (p - 1 < low) { put(true, p); return false; }
      if (!t[p - 1]) { t[p - 1] = 1; left = false; continue; }
      if (p - 2 < low) { t[p - 2] = 1; t[p - 1] = 0; put(true, p - 2); t[p - 2] = 0; put(false, p - 2); return false; }
      if (!t[p - 2]) { t[p - 2] = 1; t[p - 1] = 0; p -= 2; continue; }
      t[p - 1] = t[p - 2] = 0; p -= 3; left = false;
    } else if (t[p] != t[p + 1]) { t[p] ^= 1; t[p + 1] ^= 1; p += 2; continue; }
    else if (t[p]) { t[p + 1] = 0; left = true; continue; }
    else if (!t[p + 2]) { t[p] = t[p + 2] = 1; left = true; continue; }
    else {
      int j = 0;
      while (p - 1 - j >= low && t[p - 1 - j]) j++;
      if (p - 2 - j < low || !t[p - 2 - j]) return true;
      t[p] = t[p + 1] = t[p - 1 - j] = 1; p -= j + 3;
    }
    if (p < low) { put(false, p + 1); return false; }
  }
}
static u enc(bool L, const S &w) { u z = 1; for (char c : w) z = z * 2 + (c - 48); return z * 2 + L; }
static bool dec(u z, S &w) { bool L = z & 1; w.clear(); for (z >>= 1; z > 1; z >>= 1) w += char(48 + (z & 1)); reverse(w.begin(), w.end()); return L; }

static vector<u> all(size_t cap) {
  vector<u> q{enc(false, "")};
  unordered_set<u> have{q[0]};
  vector<Word> o;
  S w;
  long shorter = 0;
  for (size_t i = 0; i < q.size(); i++) {
    bool L = dec(q[i], w);
    for (int c = 0; c < 2; c++) {
      if (trip(L, w, c, o)) { printf("HALT %c %s\n", L ? 'L' : 'R', w.c_str()); exit(0); }
      for (auto &s : o) {
        shorter += s.w.size() < w.size();
        if (s.w.size() <= cap && have.insert(enc(s.L, s.w)).second) q.push_back(enc(s.L, s.w));
      }
    }
  }
  printf("right sides of up to %zu cells: %zu, no halt, trips that made one shorter: %ld\n", cap, q.size(), shorter);
  return q;
}

/* the automaton: a nondeterministic one on the groups, made deterministic while it is used */
static vector<vector<int>> to[2], sets;
static vector<int> next_[2];
static map<vector<int>, int> number;
static int sub(vector<int> v) {
  sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
  if (v.empty()) return -1;
  auto r = number.insert({v, (int)sets.size()});
  if (r.second) { sets.push_back(v); next_[0].push_back(-2); next_[1].push_back(-2); }
  return r.first->second;
}
static int go(int q, int b) {
  if (q < 0) return -1;
  if (next_[b][q] == -2) { vector<int> v; for (int a : sets[q]) v.insert(v.end(), to[b][a].begin(), to[b][a].end()); int r = sub(v); next_[b][q] = r; }
  return next_[b][q];
}
static int start[2], N, M, LEN, H, X;
static bool blank_ok(int q) { for (int i = 0; i < 50 && q >= 0; i++) q = go(q, 0); return q >= 0; }
static bool accepts(bool L, const S &w) { int q = start[L]; for (char c : w) q = go(q, c - 48); return blank_ok(q); }
static long words, leaks, halts;
static vector<u> fresh;
static void one(bool L, const S &w) {
  vector<Word> o;
  words++;
  bool leak = false;
  for (int c = 0; c < 2; c++) {
    if (trip(L, w, c, o)) { if (!halts++) printf("  halts: %c %s\n", L ? 'L' : 'R', w.c_str()); return; }
    for (auto &s : o) if (!accepts(s.L, s.w)) { leak = true; S y = s.w.substr(0, N); y.resize(N, '0'); fresh.push_back(enc(s.L, y)); }
  }
  leaks += leak;
}
static void every(bool L, S &w, int q) {
  if (w.size() && w.back() == '1' && blank_ok(q)) one(L, w);
  if ((int)w.size() >= LEN) return;
  for (int b = 0; b < 2; b++) { int z = go(q, b); if (z < 0) continue; w += char(48 + b); every(L, w, z); w.pop_back(); }
}
static u history(u p, int k) { /* classes of the last H gaps of the k cells p, read from the end */
  u h = 1;
  int g = 0, run = 1;
  if (!H) return 0;
  auto cls = [&] { return run <= X ? run : X + 1 + (run - X - 1) % 4; };
  for (int i = 0; i + 1 < k; i++) {
    int a = p >> i & 1, b = p >> (i + 1) & 1;
    if (a != b) { run++; continue; }
    h = h * 64 + cls() * 2 + a; run = 1;
    if (++g >= H) return h;
  }
  return (h * 64 + cls() * 2) * 4 + 1 + (k ? (p >> (k - 1) & 1) : 0) * 2;
}
static void build(const vector<u> &beg) {
  vector<u> P[2];
  S w;
  for (u z : beg) { bool L = dec(z, w); u y = 0; for (char c : w) y = y * 2 + (c - 48); P[L].push_back(y); }
  map<vector<int>, int> ids;
  map<pair<int, u>, int> group;
  vector<set<int>> T[2];
  for (auto &a : to) a.clear();
  for (auto &a : next_) a.clear();
  sets.clear(); number.clear();
  int first[2];
  for (int L = 0; L < 2; L++) {
    sort(P[L].begin(), P[L].end());
    vector<pair<u, int>> prev;
    for (int k = 0; k + M <= N; k++) {
      vector<pair<u, int>> cur;
      for (u z : P[L]) { u p = z >> (N - k - M); if (cur.empty() || cur.back().first != p) cur.push_back({p, -1}); }
      for (int h = 1; h <= M; h++) { /* number the trees of what can follow, from the leaves up */
        vector<pair<u, int>> up;
        for (size_t i = 0; i < cur.size();) {
          u p = cur[i].first >> 1;
          int ab[2] = {0, 0};
          for (; i < cur.size() && cur[i].first >> 1 == p; i++) ab[cur[i].first & 1] = cur[i].second;
          up.push_back({p, ids.insert({{h, ab[0], ab[1]}, (int)ids.size() + 1}).first->second});
        }
        cur = up;
      }
      for (auto &x : cur) x.second = group.insert({{x.second, history(x.first, k)}, (int)group.size()}).first->second;
      for (auto &a : T) a.resize(group.size());
      if (!k) first[L] = cur[0].second;
      size_t j = 0;
      if (k) for (auto &x : cur) { while (prev[j].first != x.first >> 1) j++; T[x.first & 1][prev[j].second].insert(x.second); }
      prev = cur;
    }
  }
  for (int b = 0; b < 2; b++) { T[b].resize(group.size()); for (auto &a : T[b]) to[b].push_back(vector<int>(a.begin(), a.end())); }
  for (int L = 0; L < 2; L++) start[L] = sub({first[L]});
}
/* the same trip without building words; e = the last 1.  Returns the change of length, 99 if it can halt; two = the last 1 stood two cells further in, in goL */
static int change(bool L, uint32_t w, int n, int c, bool &two) {
  int e = O + n - 1, e0 = e, p = L ? O : O - 1, low = O - 1;
  bool left = false;
  memset(t + O - 10, 0, n + 1000);
  for (int i = 0; i < n; i++) t[O + i] = w >> i & 1;
  t[O - 1] = L ? 1 : c;
  while (true) {
    if (p > O + n + 900) { puts("tape too short"); exit(1); }
    if (left) {
      if (e <= e0 - 2) two = true;
      if (p - 1 < low) return e - p + 1 - n;
      if (!t[p - 1]) { t[p - 1] = 1; left = false; continue; }
      if (p - 2 < low) return e - p + 3 - n;
      if (!t[p - 2]) { t[p - 2] = 1; t[p - 1] = 0; p -= 2; continue; }
      t[p - 1] = t[p - 2] = 0; p -= 3; left = false;
    } else if (t[p] != t[p + 1]) {
      t[p] ^= 1; t[p + 1] ^= 1;
      if (p + 1 > e) e = p + 1; else if (p + 1 == e && !t[e]) e = p;
      p += 2; continue;
    } else if (t[p]) { t[p + 1] = 0; left = true; if (p + 1 == e) e = p; continue; }
    else if (!t[p + 2]) { t[p] = t[p + 2] = 1; left = true; e = max(e, p + 2); continue; }
    else {
      int j = 0;
      while (p - 1 - j >= low && t[p - 1 - j]) j++;
      if (p - 2 - j < low || !t[p - 2 - j]) return 99;
      t[p] = t[p + 1] = t[p - 1 - j] = 1; p -= j + 3;
    }
    if (p < low) return e - p - n;
  }
}
static void trips(int len, uint32_t part) {
  long all = 0, shorter = 0, twos = 0;
  for (uint32_t z = part; z < 1u << (len - 1); z += 4) for (int k = 0; k < 3; k++) { /* row R with both cells, row L with a 0 (with a 1 it only gains 2 cells) */
    bool two = false;
    int d = change(k == 2, z | 1u << (len - 1), len, k & 1, two);
    all++; shorter += d < 0; twos += two;
  }
  printf("words of %d cells, part %u: trips %ld, shorter %ld, last 1 two cells further in %ld\n", len, part, all, shorter, twos);
}
int main(int c, char **v) {
  if (c < 3) return 2;
  if (!strcmp(v[1], "trips") && c > 3) { trips(atoi(v[2]), atoi(v[3])); return 0; }
  vector<u> q = all(atoi(v[2]));
  if (strcmp(v[1], "group") || c < 8) return 0;
  N = atoi(v[3]); M = atoi(v[4]); LEN = atoi(v[5]); H = atoi(v[6]); X = atoi(v[7]);
  vector<u> beg;
  S w;
  for (u z : q) { bool L = dec(z, w); w = w.substr(0, N); w.resize(N, '0'); beg.push_back(enc(L, w)); }
  for (int round = 0;; round++) {
    sort(beg.begin(), beg.end()); beg.erase(unique(beg.begin(), beg.end()), beg.end());
    build(beg);
    words = leaks = halts = 0; fresh.clear();
    for (int L = 0; L < 2; L++) every(L, w = "", start[L]);
    size_t old = beg.size();
    beg.insert(beg.end(), fresh.begin(), fresh.end());
    sort(beg.begin(), beg.end()); beg.erase(unique(beg.begin(), beg.end()), beg.end());
    printf("round %d: beginnings %zu, groups %zu, words %ld, leaks %ld, halts %ld, new beginnings %zu\n", round, old, to[0].size(), words, leaks, halts, beg.size() - old);
    fflush(stdout);
    if (halts || beg.size() == old) return 0;
  }
}
