// tent36: the rule map of 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE, 36 rules at once: the halt hunt of tentfast.c, 3.5 times as fast (no step counts).
//   ./tent36 X Y RULES0 RULES [slow]      from B(X, Y) after RULES0 rules on to RULES rules; "slow" takes every rule singly
//   ./tent36 job RULES                    longrun job: goes on from $LR_CKPT/state.txt (x y rules cnt[33]), which it writes every 5 minutes
// Coordinates n = 2x + y, d = 2x - y (lean/Tent.lean): a rule folds (d > 0) or doubles (d < 0), d' = n - 2|d| + a small number, and n grows
// by 1, 3 or 4. The small numbers depend only on the word of folds and doubles and on the parities of n and y. So one table step takes 12 rules.
// The word is read off the binary digits of (n + d) / 2n (fold where two neighbouring digits differ, the first against 0), three table steps from one
// product with 1/n. That guess is wrong only if some |d| on the way is small. The error at rule i is at most 2^i (13 + e), e <= 54 the error of
// the first product, and a small |d| at rule i puts the state after 36 rules within 2^36 (26 + e) of d = n or d = -n, whether the guess was wrong or not.
// States within 2^43 of those ends are therefore thrown away and taken again: by single table steps with the same test (2^19), and by single rules
// if that fails too. So every state with |d| < 100 is met singly, and the halt (d = -1, y odd) cannot be skipped.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;
const int K = 12, G = 1 << K;
struct Part { int C; short a, s; };                    // d' = +-2^12 d + A n + C, n' = n + a, s = parities of n' and y'
struct alignas(64) Entry { Part t[4]; ll A, S; } T[G];  // S = -1 for the minus sign
struct State { ll n, d; };

static inline bool rule(State& z) {  // false = halt
  ll n = z.n, d = z.d, y = (n - d) / 2;
  if (d <= -3) z = {n + 1, n + 2 * d + 7};
  else if (!(y & 1)) {
    if (d >= 0) z = {n + 4, n - 2 * d + 4};
    else z = {n + d + 2, n + d + 2};                   // d = -2: B(x, 2x + 2) -> B(2x + 1, 0)
  } else if (d >= 3) z = {n + 3, n - 2 * d + 9};
  else if (d == 1) z = {n + 3, 5 - n};                 // B(x, 2x - 1) -> B(2, 4x - 2)
  else return false;                                   // d = -1: B(x, 2x + 1)
  return true;
}

static void tables() {
  for (int g = 0; g < G; g++)
    for (int s = 0; s < 4; s++) {
      ll A = 0, C = 0, a = 0, m = 1;
      int pn = s & 1, py = s >> 1;
      for (int i = K - 1; i >= 0; i--) {
        bool fold = g >> i & 1;
        int c = !fold ? 7 : py ? 9 : 4, da = !fold ? 1 : py ? 3 : 4;
        int q = fold ? -2 : 2;
        py = !fold || py ? pn ^ 1 : pn;                // y' = -d - 3, d - 3 or d, and d has the parity of n
        C = q * C + a + c; A = q * A + 1; m *= q; a += da; pn = (pn + da) & 1;
      }
      T[g].t[s] = {(int)C, (short)a, (short)(pn | py << 1)}; T[g].A = A; T[g].S = m < 0 ? -1 : 0;
    }
}

const ll BIG = 1ll << 48, MARGIN = 1ll << 43;
ull cnt[33];                                           // states with y odd by y - (2x + 1) = -16..16
static inline int parities(ll n, ll d) { return (n & 1) | ((n - d) >> 1 & 1) << 1; }
static inline ll step(const Entry& e, const Part& p, ll n, ll d) { return (((d << K) ^ e.S) - e.S) + e.A * n + p.C; }

// up to rule N; false = halt at rule r
static bool run(State& z, ull& r, ull N, bool slow) {
  auto inverse = [](ll n) { return (ull)(ll)(0x1p111 / (double)n); };
  ull I = z.n >= BIG ? inverse(z.n) : 0;
  auto single = [&] {
    ll e = -z.d - 1;
    if (e >= -16 && e <= 16 && ((z.n - z.d) / 2 & 1)) {
      cnt[e + 16]++;
      if (e >= -4 && e <= 4) { printf("near rule %llu B(%lld, %lld) d %lld\n", r, (z.n + z.d) / 4, (z.n - z.d) / 2, e); fflush(stdout); }
    }
    return rule(z);
  };
  while (r < N) {
    if (slow || z.n < BIG || r + 36 > N) { if (!single()) return false; r++; if (z.n >= BIG) I = inverse(z.n); continue; }
    ll n = z.n, d = z.d;
    ull U = (ull)((unsigned __int128)(ull)(n + d) * I >> 64) >> 12, g = U ^ U >> 1;
    I = inverse(n + 90);                               // for the next round, whose n is n + 36 to n + 144
    const Entry &e1 = T[g >> 24 & (G - 1)], &e2 = T[g >> 12 & (G - 1)], &e3 = T[g & (G - 1)];
    const Part &p1 = e1.t[parities(n, d)], &p2 = e2.t[p1.s], &p3 = e3.t[p2.s];
    ll n1 = n + p1.a, n2 = n1 + p2.a, n3 = n2 + p3.a;
    ll d3 = step(e3, p3, n2, step(e2, p2, n1, step(e1, p1, n, d)));
    if (__builtin_expect(d3 < n3 - MARGIN && d3 > MARGIN - n3, 1)) { z = {n3, d3}; r += 36; continue; }
    for (int j = 0; j < 3; j++) {
      ll n = z.n, d = z.d, m = MARGIN >> 24;
      ull U = (ull)((double)(n + d) / (double)n * 0x1p11);
      const Entry& e = T[(U ^ U >> 1) & (G - 1)];
      const Part& p = e.t[parities(n, d)];
      ll n1 = n + p.a, d1 = step(e, p, n, d);
      if (d1 < n1 - m && d1 > m - n1) { z = {n1, d1}; r += 12; continue; }
      for (int i = 0; i < 12; i++) { if (!single()) return false; r++; }
    }
    I = inverse(z.n);
  }
  return true;
}

static void show(const char* s, const State& z, ull r) { printf("%s %llu B(%lld, %lld)\n", s, r, (z.n + z.d) / 4, (z.n - z.d) / 2); fflush(stdout); }

int main(int c, char** v) {
  tables();
  if (c >= 5) {
    ll x = atoll(v[1]), y = atoll(v[2]);
    ull r = strtoull(v[3], 0, 10);
    State z{2 * x + y, 2 * x - y};
    bool ok = run(z, r, strtoull(v[4], 0, 10), c > 5);
    show(ok ? "rules" : "HALT at rule", z, r);
    for (ull k : cnt) printf("%llu ", k);
    puts("");
    return 0;
  }
  if (c < 3 || !getenv("LR_CKPT")) { fputs("tent36 X Y RULES0 RULES [slow], or: tent36 job RULES with LR_CKPT set\n", stderr); return 2; }
  string dir = getenv("LR_CKPT"), name = dir + "/state.txt";
  ull N = strtoull(v[2], 0, 10), r;
  ll x, y;
  ifstream in(name);
  if (!in) in.open("start.txt");
  if (!(in >> x >> y >> r)) { fputs("no state\n", stderr); return 2; }
  for (ull& k : cnt) in >> k;
  if (!in) { fputs("bad state\n", stderr); return 2; }
  in.close();
  State z{2 * x + y, 2 * x - y};
  auto save = [&](const string& file, const string& text) {
    string tmp = file + ".tmp";
    FILE* f = fopen(tmp.c_str(), "w");
    bool ok = f && fputs(text.c_str(), f) >= 0;
    ok = f && !fclose(f) && ok;
    if (!ok || rename(tmp.c_str(), file.c_str())) { perror(file.c_str()); exit(1); }
  };
  while (r < N) {
    auto t0 = chrono::steady_clock::now();
    ull from = r;
    while (r < N && chrono::steady_clock::now() - t0 < chrono::minutes(5))
      if (!run(z, r, min(N, r + 36000000000ull), false)) {
        show("HALT at rule", z, r);
        save(dir + "/HALT.txt", "HALT at rule " + to_string(r) + " from B(" + to_string((z.n + z.d) / 4) + ", " + to_string((z.n - z.d) / 2) + ")\n");
        save(dir + "/PROGRESS", "HALT at rule " + to_string(r));
        return 0;
      }
    if (z.n > (1ll << 51)) { fputs("n is over 2^51, beyond what the margins were worked out for\n", stderr); return 3; }
    string s = to_string((z.n + z.d) / 4) + " " + to_string((z.n - z.d) / 2) + " " + to_string(r);
    for (ull k : cnt) s += " " + to_string(k);
    save(name, s + "\n");
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    char t[120]; snprintf(t, sizeof t, "rules %llu, %.3g a second, no halt", r, (r - from) / sec);
    save(dir + "/PROGRESS", t);
    puts(t); fflush(stdout);
  }
  return 0;
}
