// 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA as a program on a list of block lengths (lean/Blocks.lean: op, core, next;
// `halts_iff_program` is the equivalence), run phase after phase.
//
// The tape at a sample is 1^o1 0^z1 ... 1^on 0^zn 1^K 0^Z, here left to right (Lean keeps the list nearest K first).
// A round changes the right end of the list, down to the deepest carry.  `run` caches, for a suffix of the list and
// K mod 4, all rounds until one would read left of the suffix, so a phase of about K/2 rounds costs a few thousand.
// K and Z are exact integers (GMP).  Nothing here runs the machine: only the rules proved in Lean are used.
//
//   g++ -O3 -std=c++17 -o blocks c/blocks.cpp -lgmpxx -lgmp
//   ./blocks run N [EVERY] [SECONDS] [phases.tsv]     from the state on stdin ("" = blank tape) to phase N; prints the
//                                                     events and every EVERY-th phase; compares c and the word length
//                                                     with the table; keeps the state in blocks.state
//   ./blocks tail N B [SECONDS]                       right end only: the leftmost block of the input becomes a wall
//                                                     and what is left of it is dropped; K is kept to its last B bits
//                                                     (B about 4 times the number of blocks); quiet countdowns are
//                                                     skipped.  Predicts events and halts from the right end alone.
// state: "n K" on the first line, then the list o1 z1 ... on zn.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>
using namespace std;
typedef vector<int> V;
typedef mpz_class Z;

static int mod4(const Z &a) { return (int)mpz_fdiv_ui(a.get_mpz_t(), 4); }

// One round at the block c >= 3 with the list L[S..) on its left.  Only c mod 2 is read (and c itself when the block
// joins the next one), so c may stand for a longer block of the same class.  `base`: nothing but blank tape is left
// of L[S].  Otherwise a round that would read left of L[S] changes nothing and returns false.
static bool op(V &L, long long &c0, bool base, long S = 0) {
  static V chain;  // carries: odd blocks whose gap is 2, right to left
  long i = L.size(), top = 0;
  if ((long)chain.size() < i + 2) chain.resize(2 * i + 64);
  int *p = L.data();
  long long c = c0;
  while (i > S && p[i - 1] == 2 && (c & 1)) {
    i -= 2;
    chain[top++] = (int)c;  // the outermost entry is replaced by c0 below
    c = p[i] + 1;
  }
  if (i == S && !base) return false;
  int z = i > S ? p[i - 1] : 0, o = i > S ? p[i - 2] : 0;
  long long r = i > S && z == 1 ? c + o - 1 : c & 1 ? c - 3 : c - 1;
  L.resize(i + 2 * top + 4);
  p = L.data();
  long w = i;
  if (i == S) {
    if (c & 1) p[w++] = 2, p[w++] = 3;
  } else if (z == 1) w -= 2;
  else if (!(c & 1)) p[w - 1]--;
  else if (z >= 5) p[w - 1] -= 4, p[w++] = 2, p[w++] = 3;
  else p[w - 2] += z - 2, p[w - 1] = 3;
  while (top) {
    if (r == 0) p[w - 1] += 4;  // the block is used up; there is a gap to its left (Lean: op_good)
    else p[w++] = (int)r, p[w++] = 4;
    r = --top ? (long long)chain[top] - 3 : c0 - 3;
  }
  L.resize(w);
  c0 = r;
  return true;
}

struct Rec { V L; Z drop, most, n; };
static unordered_map<string, Rec> memo;
static string key(const V &L, size_t S, int k) {
  string s((const char *)(L.data() + S), (L.size() - S) * sizeof(int));
  s.push_back((char)k);
  return s;
}

// Rounds inside L[S..) from a block of class k mod 4, until one would read left of L[S] (true) or the block would lose
// more than `budget` (false).  D: what the block lost, n: rounds, mx: the most it had lost at any time.
static bool run(V &L, size_t S, int k, const Z &budget, Z &D, Z &n, Z &mx) {
  string ky = key(L, S, k);
  auto it = memo.find(ky);
  if (it != memo.end() && it->second.most <= budget) {
    const Rec &r = it->second;
    L.resize(S);
    L.insert(L.end(), r.L.begin(), r.L.end());
    D = r.drop, n = r.n, mx = r.most;
    return true;
  }
  D = 0, n = 0, mx = 0;
  Z d, s, x, b;
  V keep;
  while (true) {
    if (L.size() > S + 2) {
      b = budget - D;
      bool e = run(L, S + 2, mod4(Z(k - D)), b, d, s, x);
      x += D;
      if (x > mx) mx = x;
      D += d, n += s;
      if (!e) return false;
    }
    b = budget - D;
    if (b < 3000000000L) keep = L;
    const long long big = 1000000000LL + mod4(Z(k - D));
    long long c = big;
    if (!op(L, c, false, S)) {
      Rec &r = memo[ky];
      r.L.assign(L.begin() + S, L.end());
      r.drop = D, r.most = mx, r.n = n;
      return true;
    }
    if (b < (long)(big - c)) { L = keep; return false; }
    D += (long)(big - c), n += 1;
    if (D > mx) mx = D;
  }
}

// From the start of a phase (Z = 1) to the start of the next one; false: the machine halts.
static bool phase(V &L, Z &K) {
  const int LOW = 60;  // below this the rounds are done one at a time, with K exact
  Z ones = 1;          // the zeros given back
  memo.clear();
  while (true) {
    if (K == 0) {  // norm
      if (L.empty()) { fprintf(stderr, "empty list\n"); exit(1); }
      ones += L.back(), L.pop_back();
      K = L.back(), L.pop_back();
    }
    if (mpz_even_p(ones.get_mpz_t())) return false;
    if (K == 2) {
      K = ones + 5;
      if (!L.empty() && --L.back() == 0) L.pop_back(), K += L.back(), L.pop_back();
      return true;
    }
    if (K > LOW) {
      Z D, n, mx;
      run(L, 0, mod4(K), K - LOW, D, n, mx);
      K -= D, ones += 4 * n;
    }
    long long c = K > 1000000000 ? 1000000000LL + mod4(K) : K.get_si(), c1 = c;
    op(L, c1, true);
    K -= (long)(c - c1), ones += 4;
  }
}

static long cells(const V &L) { long s = 0; for (int x : L) s += x; return s; }
static void state(const char *f, long n, const Z &K, const V &L) {
  string t = string(f) + ".tmp";
  { ofstream o(t); o << n << " " << K.get_str() << "\n"; for (size_t i = 0; i < L.size(); i++) o << (i ? " " : "") << L[i]; o << "\n"; }
  rename(t.c_str(), f);
}
static void show(long n, const Z &c, const V &L, double s) {
  printf("%ld c %s cells %ld blocks %zu last", n, c.get_str().c_str(), cells(L), L.size() / 2);
  for (size_t j = L.size() > 16 ? L.size() - 16 : 0; j < L.size(); j += 2) printf(" %d_%d", L[j], L[j + 1]);
  printf(" %.1fs\n", s);
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: see the source\n"); return 1; }
  string mode = argv[1], l, ks;
  long n = 0, N = atol(argv[2]);
  Z K = 2, c;  // blank tape: the sample 1^2 0 at step 2, counted as phase 0
  V L;
  if (getline(cin, l) && !l.empty()) {
    stringstream a(l); a >> n >> ks; K = Z(ks);
    getline(cin, l); stringstream b(l); int x; while (b >> x) L.push_back(x);
  }
  auto t0 = chrono::steady_clock::now();
  auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (mode == "run") {
    long every = argc > 3 ? atol(argv[3]) : 100, same = 0;
    double lim = argc > 4 ? atof(argv[4]) : 1e18;
    unordered_map<long, pair<long, long>> tab;
    if (argc > 5) {
      ifstream f(argv[5]);
      while (getline(f, l)) if (isdigit(l[0])) { stringstream q(l); long a, b, e; q >> a >> b >> e; tab[a] = {b, e}; }
    }
    while (n < N && secs() < lim) {
      Z K0 = K;
      if (!phase(L, K)) { printf("HALT in the phase after phase %ld\n", n); return 0; }
      n++, c = K - 2 * K0;
      auto it = tab.find(n);
      if (it != tab.end()) {
        if (c != it->second.first || cells(L) != it->second.second) { printf("DIFFERS from the table at phase %ld\n", n); return 1; }
        same++;
      }
      if (c != 2 || n % every == 0) show(n, c, L, secs());
      if (n % 250 == 0) state("blocks.state", n, K, L);
    }
    state("blocks.state", n, K, L);
    printf("phase %ld, no halt; %ld phases equal the table\n", n, same);
  } else {
    const int WALL = 100000000, B = atoi(argv[3]);
    double lim = argc > 4 ? atof(argv[4]) : 1e18;
    Z top = Z(1) << B, r;
    V P;
    L[0] = WALL;
    while (n < N && secs() < lim) {
      mpz_fdiv_r_2exp(r.get_mpz_t(), K.get_mpz_t(), B);
      K = top + r;
      Z K0 = K;
      V L0 = L;
      if (!phase(L, K)) { printf("%ld HALT, the list was", n); for (size_t j = L0.size() > 24 ? L0.size() - 24 : 0; j < L0.size(); j += 2) printf(" %d_%d", L0[j], L0[j + 1]); puts(""); return 0; }
      n++, c = K - 2 * K0;
      L.erase(L.begin(), max_element(L.begin(), L.end()));
      L[0] = WALL;
      if (c != 2) show(n, c, L, secs());
      if (L.size() <= 4) { printf("%ld list used up\n", n); return 0; }
      // quiet: only the last block changed, by one, and K = -2 to B bits: skip the countdown
      bool quiet = P.size() == L.size() && equal(P.begin() + 1, P.end() - 2, L.begin() + 1) && P.back() == 3 &&
                   L.back() == 3 && L[L.size() - 2] == P[P.size() - 2] - 1;
      Z e = K + 2;
      if (quiet && L[L.size() - 2] > 8 && mpz_scan1(e.get_mpz_t(), 0) >= (mp_bitcnt_t)B)
        n += L[L.size() - 2] - 6, L[L.size() - 2] = 6;
      P = L;
    }
    printf("stopped at phase %ld, %zu blocks\n", n, L.size() / 2);
  }
}
