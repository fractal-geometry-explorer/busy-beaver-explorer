// Tests of the start set L0 (FRONTS-PUSHDOWN.md, "Every packing of fronts and walls"):
// words c, then entries from {1, 3, 4}, each 4 directly after a 1 that is not c itself.
//   g++ -O2 -o /tmp/allfronts allfronts.cpp
//   /tmp/allfronts all 13          every word with c = 1..5 and up to 13 entries, 60 + 6 * length trips each
//   /tmp/allfronts random 1 20 7   seed 1, 20 seconds, 0 to 7 copies of X between tokens
//   /tmp/allfronts real 20000      trips of the blank-tape run (raw machine) at which its word is in L0
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <vector>
typedef std::vector<uint8_t> V;

// The trip map of py/stack.py. S is the word reversed: S.back() = c.
struct Sim {
  V S, a, out;
  int pop() { if (S.empty()) return 0; int x = S.back(); S.pop_back(); return x; }
  int peek(size_t i) const { return i < S.size() ? S[S.size() - 1 - i] : 0; }
  static void block(V &o, int x, int pend) {
    size_t k = o.size();
    if (x % 2 == 0) o.insert(o.end(), x / 2, 1);
    else { o.push_back(2); o.insert(o.end(), (x - 3) / 2, 1); }
    o[k] += pend;
  }
  bool trip() {  // true = the machine halts in this trip
    a.clear(); out.clear();
    a.push_back(pop());
    while (peek(0) == 1) { pop(); a.push_back(pop() + 1); }
    int t = peek(0), end, cB = 0;
    if (t >= 2) { pop(); end = 0; }
    else if (peek(1) >= 1) { pop(); cB = pop(); end = 1; a.back()++; }
    else if (peek(2) == 0) { pop(); pop(); pop(); end = 2; a.back()++; }
    else return true;
    int pend = 0;
    for (size_t j = 0; j < a.size(); j++) {
      int x = a[j];
      if (end == 1 && j + 1 == a.size()) { block(out, x + 2, pend); out.push_back(cB); break; }
      if (x == 1) { pend += 3; continue; }
      block(out, x, pend); pend = 2;
    }
    if (end == 0) { out.push_back(1 + pend); out.push_back(t - 2); }
    if (end == 2) out.push_back(1 + pend);
    for (size_t i = out.size(); i-- > 0;) S.push_back(out[i]);
    size_t z = 0;
    while (z < S.size() && S[z] == 0) z++;
    S.erase(S.begin(), S.begin() + z);
    return false;
  }
};
static long halt_time(const V &w, long cap) {  // -1 = no halt within cap trips
  Sim s; s.S.assign(w.rbegin(), w.rend());
  for (long t = 0; t < cap; t++) if (s.trip()) return t;
  return -1;
}
static std::string str(const V &w) { std::string r; for (int x : w) r += char('0' + x); return r; }
static bool in_L0(const V &w) {
  if (w.empty() || w[0] < 1 || w[0] > 5) return false;
  for (size_t i = 1; i < w.size(); i++) {
    if (w[i] != 1 && w[i] != 3 && w[i] != 4) return false;
    if (w[i] == 4 && (i < 2 || w[i - 1] != 1)) return false;
  }
  return true;
}
static void all(int L) {
  std::vector<V> cur;
  for (int c = 1; c <= 5; c++) cur.push_back(V{(uint8_t)c});
  for (int l = 0; l <= L; l++) {
    long h = 0;
    for (auto &w : cur) if (halt_time(w, 60 + 6 * (l + 1)) >= 0) { if (!h++) printf("halts: %s\n", str(w).c_str()); }
    printf("entries %d words %zu halts %ld\n", l, cur.size(), h);
    std::vector<V> n;
    if (l < L) for (auto &w : cur) for (int x : {1, 3, 4}) {
      V v = w; v.push_back(x);
      if (in_L0(v)) n.push_back(v);
    }
    cur.swap(n);
  }
}
static void random_words(int seed, double sec, int span) {
  std::mt19937 g(seed);
  const char *tok[] = {"31", "11", "3", "1", "14"};
  long n = 0, h = 0, trips = 0; clock_t t0 = clock();
  while ((clock() - t0) / (double)CLOCKS_PER_SEC < sec) {
    V w{(uint8_t)(1 + g() % 5)};
    auto gap = [&](int k) { while (k--) { w.push_back(1); w.push_back(3); } };
    gap(g() % (span + 1));
    for (int m = 2 + g() % 14; m--;) {
      for (const char *f = tok[g() % 5]; *f; f++) w.push_back(*f - '0');
      gap(g() % (span + 1));
    }
    for (int k = g() % 6; k--;) { w.push_back(1); w.push_back(4); }
    if (!in_L0(w)) { printf("not in L0: %s\n", str(w).c_str()); exit(1); }
    long cap = 40 + 3 * w.size(), t = halt_time(w, cap);
    n++; trips += t < 0 ? cap : t;
    if (t >= 0 && !h++) printf("halts: %s\n", str(w).c_str());
  }
  printf("random words %ld trips %ld halts %ld\n", n, trips, h);
}
static void real(long T) {  // raw machine; also compares each trip with Sim
  const char *tm = "1RB1RA1RC0RE0RD1LE0LE---1LF0LC0RA1LC";
  std::vector<uint8_t> tape(3 * T + 1000); long p = 2 * T + 500, left = p, right = p; int q = 0;
  long n = 0, in = 0, first = -1, checked = 0; Sim s; bool have = false;
  while (n < T) {
    const char *r = tm + 6 * q + 3 * tape[p];
    if (r[2] == '-') { printf("HALT\n"); return; }
    tape[p] = r[0] - '0'; p += r[1] == 'R' ? 1 : -1; q = r[2] - 'A';
    right = std::max(right, p);
    if (p >= left) continue;
    left = p;
    if (q != 5) { if (have) { printf("left end entered in state %c\n", 'A' + q); return; } continue; }
    n++;  // a trip starts: runs 1^u 0 to the right of the head
    V w; int u = 0;
    for (long i = p + 1; i <= right + 1; i++) if (tape[i]) u++; else { w.push_back(u); u = 0; }
    while (w.size() && !w.back()) w.pop_back();
    if (in_L0(w)) { in++; if (first < 0) first = n, printf("first at trip %ld: %s\n", n, str(w).c_str()); }
    if (have) { if (s.trip()) { printf("Sim halts\n"); return; } V v(s.S.rbegin(), s.S.rend()); if (v != w) { printf("Sim differs at trip %ld: %s / %s\n", n, str(v).c_str(), str(w).c_str()); return; } checked++; }
    s.S.assign(w.rbegin(), w.rend()); have = true;
  }
  printf("trips %ld in L0 %ld; Sim agrees on %ld trips\n", n, in, checked);
}
int main(int c, char **v) {
  if (c > 2 && !strcmp(v[1], "all")) all(atoi(v[2]));
  else if (c > 4 && !strcmp(v[1], "random")) random_words(atoi(v[2]), atof(v[3]), atoi(v[4]));
  else if (c > 2 && !strcmp(v[1], "real")) real(atol(v[2]));
  else { fprintf(stderr, "usage: allfronts all L | random SEED SECONDS SPAN | real TRIPS\n"); return 2; }
}
