// The counted pass map of 1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB, about 10^7 passes a second.
//
// This is `passF` of lean/Fast.lean: the block machine of lean/Recur.lean on words kept run by run, with the loop over the words
// `0 1 1` done in one step.  A pass takes about 6 steps of the block machine whatever the length of the blocks.
//
// usage: g++ -O2 -o passes passes.cpp && ./passes PASSES
// At every power of ten (and at the end) it prints the pass, the machine steps so far, the last block, the number of blocks to
// its left, the smallest last block since the line before, and how many falls (runs of passes that each shrink the last block)
// of each length there were.  It stops at a halt.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
typedef long long ll;
typedef __int128 LL;
struct Run { ll m, v; };       // m words `0 1^v`

static std::vector<ll> L;      // blocks to the left, the nearest last
static std::vector<Run> W;     // words to the right, the nearest last
static LL S = 183;             // steps: the fourth pass start, 1^10 0 1^3 A>0
static ll P = 0;

static void stop(const char *why) { printf("%s in pass %lld\n", why, P); exit(0); }
static void pushm(ll m, ll v) {
  if (m <= 0) return;
  if (!W.empty() && W.back().v == v) W.back().m += m; else W.push_back({m, v});
}
static void push(ll v) { pushm(1, v); }
static ll pop() { ll v = W.back().v; if (--W.back().m == 0) W.pop_back(); return v; }
static void tw(ll a, ll j, ll k) { if (j == 0) push(a + k); else { push(2 + k); pushm(j - 1, 2); push(a); } }
static void zeros(ll k) { L.insert(L.end(), k, 0); }
static void pad() { if (L.size() < 4) L.insert(L.begin(), 4 - L.size(), 0); }
static LL aph(LL t, LL y) { return t * (10 * y + 18) + 20 * t * (t - 1); }
static std::string dec(LL x) { std::string s; do s += char('0' + int(x % 10)); while (x /= 10); std::reverse(s.begin(), s.end()); return s; }

// a recursive pass, last block n + 1 = 3j: the new n
static ll recursive(ll n) {
  ll j = n / 3 + 1, h = 0;
  S += 7 * j; W.clear(); pushm(j, 2); push(1); push(0);
  for (char q = 'B';;) {
    pad();
    ll a = L.back();
    if (q == 'A' && h) { L.back() = a + h; S += h; h = 0; }
    else if (q == 'A') {
      if (W.empty()) { if (!a) stop("not covered"); S += 3; L.pop_back(); return a - 1; }
      if (W.back().v == 2 && W.back().m >= 2) {                   // the loop: i rounds of two words 0 1 1
        LL i = W.back().m / 2;
        S += 18 * i + 10 * (LL)a * i + 20 * i * (i - 1);
        L.back() = a + 4 * i; L[L.size() - 2] += 2 * i;
        if (W.back().m % 2) W.back().m = 1; else W.pop_back();
        continue;
      }
      ll k = pop(); if (!k) stop("not covered");
      S += 3 * k + 1; zeros(k - 1); L.push_back(1); q = 'B';
    } else if (q == 'D' || q == 'E') {
      if (W.empty()) stop("halt");
      ll e = q == 'E', k = pop(); if (!k) stop("not covered");
      h = 0; L.back() = a + 2 + e;
      if (k == 1) { q = 'D'; S += 2 + e; }
      else if (k == 2) { L.push_back(0); q = 'F'; S += 3 + e; }
      else { zeros(k - 3); L.push_back(1); q = 'B'; S += 3 * k - 5 + e; }
    } else if (q == 'F') {
      if (W.empty()) { S += 4; L.pop_back(); return a; }
      ll k = pop(); L.back() = a + k + 1; q = 'A'; S += k + 1;
    } else if (q == 'C') {
      if (W.empty()) stop("not covered");
      ll k = pop();
      if (a > 0 && k == 1 && !W.empty()) { ll w = pop(); L.back() = 0; push(w + a); push(1); S += 9 * (LL)a; }
      else if (a > 0) { L.back() = a - 1; zeros(k); L.push_back(1); q = 'B'; S += 3 * k + 3; }
      else {
        if (!k) stop("not covered");
        L.pop_back(); L.back() += 2;
        if (k == 1) { L.push_back(0); q = 'F'; S += 4; } else { zeros(k - 2); L.push_back(1); q = 'B'; S += 3 * k - 1; }
      }
    } else {                                                      // B
      size_t z = L.size();
      if (W.empty()) {
        if (L[z - 1] != 1 || L[z - 2] != 0) stop("not covered");
        ll y = L[z - 3]; S += 10 * (LL)y + 12; L.resize(z - 3); L.back() += 2; return y + 1;
      }
      ll k = pop(), t = a / 3; L.pop_back(); ll c = L.back();
      if (a % 3 == 1) { tw(1, t, k); push(0); S += 7 * t + 2; }
      else if (a == 2) { L.back() = c + 3; q = 'E'; h = k + 1; S += 6; }
      else if (a % 3 == 2) { L.back() = c + 3; q = 'E'; h = 1; tw(2, t - 1, k); S += 7 * (t - 1) + 13; }
      else if (k == 0) { q = 'C'; tw(1, t, 0); S += 7 * t + 1; }
      else if (a == 0) { q = 'C'; push(k + 1); S += 1; }
      else {
        L[L.size() - 2] += 2; L.back() = c + 2; q = 'A'; S += 10 * (LL)c + 14;
        if (a == 3) h = k + 1; else { h = 1; tw(2, t - 2, k); S += 7 * (t - 1); }
      }
    }
  }
}

static ll pass(ll n) {
  if (n % 3 == 2) return recursive(n);
  pad();
  if (n == 0) stop("halt");
  ll x = L.back(), t = n / 6;
  if (n == 3) { L.back() = x + 6; S += 19; return 0; }
  if (n % 6 == 3) { t--; L.back() = x + 2 * t + 8; S += 54 * (LL)t + 81 + aph(t, 3); return 4 * t + 4; }
  if (n % 6 == 0) { t--; L.back() = x + 2 * t + 6; S += 14 * t + 28 + aph(t, 3); return 4 * t + 2; }
  L.pop_back();
  if (n % 6 == 1) { L.back() += 2 * t + 2; S += 10 * x + 14 * t + 16 + aph(t, x + 3); return x + 4 * t + 2; }
  L.back() += 2 * t + 4;
  S += t ? 10 * x + 14 * t + 24 + 10 * (x + 3) + 21 + aph(t - 1, x + 7) + 10 * (x + 4 * t + 3) + 12 : 20 * x + 69;
  return x + 4 * t + 4;
}

int main(int argc, char **argv) {
  ll N = argc > 1 ? atoll(argv[1]) : 1000000, n = 2, next = 1000, low = 1LL << 62, falls = 0;
  std::map<ll, ll> length;
  L = {10};
  while (P < N) {
    P++;
    ll old = n;
    n = pass(n);
    size_t z = 0; while (z < L.size() && !L[z]) z++;
    if (z) L.erase(L.begin(), L.begin() + z);
    if (n < old) falls++; else if (falls) { length[falls]++; falls = 0; }
    low = std::min(low, n + 1);
    if (P == next || P == N) {
      printf("pass %lld step %s last %lld blocks %zu lowest %lld falls", P, dec(S).c_str(), n + 1, L.size(), low);
      for (auto &f : length) printf(" %lld:%lld", f.first, f.second);
      puts(""); fflush(stdout);
      if (P == next) next *= 10;
      low = 1LL << 62;
    }
  }
}
