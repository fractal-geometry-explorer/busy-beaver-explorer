// The family of lists F 1 12 0 2 that the four holdouts with this table reach (F = 7 here, 1, 31 and 33 for the others;
// proved in lean/Family.lean), and the halting rate of random lists.  The visit map is the one of py/visit.py
// (lean/Rebuild.lean).
//
//   g++ -O2 -std=c++17 -o family family.cpp
//   ./family scan FIRST STEP LAST LOG       for F = FIRST, FIRST+STEP, ... <= LAST: does F 1 12 0 2 halt in 2^LOG visits?
//   ./family random V COUNT LOG SEED        COUNT random lists of 6 odd counters, the first at most about 2V, each next
//                                           range 2.5 times larger: how many halt within 2^LOG visits
//   ./family pair COUNT SEED                small odd counters x, e behind a first counter 1, all separators 1, the rest
//                                           odd and large (a list right after a rebuild): how many halt in 3,000 visits
//   ./family print SEED COUNT               random lists and their next list, for py/visit.py's rule (see py/smallpairs.py)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <vector>
using namespace std;
typedef long long ll;
typedef pair<int, ll> Sep;  // (separator right of a counter, the counter)
enum { GO, HALT, STUCK };

struct List {
  ll k;           // the last counter
  vector<Sep> p;  // the others, the far end first
};

static int visit(List &s) {
  static vector<ll> bl;  // the crossed counters, bl.back() nearest to the carry
  bl.clear();
  ll k = s.k;
  auto &p = s.p;
  auto back = [&] { for (size_t i = bl.size(); i-- > 0;) p.push_back({0, bl[i]}); };
  auto rebuild = [&](ll w) {
    if (bl.empty()) p.push_back({0, k + w + 2});
    else {
      p.push_back({1, bl.back() + w + 1});
      for (size_t i = bl.size() - 1; i-- > 0;) p.push_back({1, bl[i]});
      p.push_back({0, k + 1});
    }
    s.k = 2;
    return GO;
  };
  for (;;) {
    ll v = bl.empty() ? k : bl.back();
    if (p.empty()) { if (v & 1) bl.push_back(0); return rebuild(0); }
    size_t n = p.size();
    auto [sep, c] = p.back();
    if (v & 1) {
      if (!sep) { bl.push_back(c); p.pop_back(); }
      else if (c) { p.back() = {0, c - 1}; back(); s.k = k + 3; return GO; }
      else if (n >= 2 && p[n - 2].first) return HALT;
      else {
        ll d = n >= 2 ? p[n - 2].second : 0;
        (bl.empty() ? k : bl.back()) += d + 1;
        p.resize(n >= 2 ? n - 2 : 0);
      }
    } else if (sep) {
      if (!bl.empty() && !v) return STUCK;
      p.back().first = 0;
      if (bl.empty()) { s.k = k + 2; return GO; }
      bl.back()--;
      back();
      s.k = k + 3;
      return GO;
    } else if (c) { p.back().second--; back(); s.k = k + 3; return GO; }
    else if (n >= 2 && !p[n - 2].first && p[n - 2].second) { ll x = p[n - 2].second - 1; p.pop_back(); p.back() = {1, x}; return rebuild(0); }
    else if (n >= 3 && !p[n - 2].first && !p[n - 3].first) { ll w = p[n - 3].second; p.resize(n - 3); return rebuild(w); }
    else return STUCK;
  }
}

// the normal form (`red`): an empty counter with a 0 right of it and a 1 or the end left of it is absorbed
static void normalize(List &s) {
  bool need = false;
  auto &p = s.p;
  for (size_t i = 0; i < p.size(); i++) need |= !p[i].second && !p[i].first && (!i || p[i - 1].first);
  if (!need) return;
  vector<Sep> o;
  for (size_t i = 0; i < p.size(); i++) {
    auto [sep, d] = p[i];
    ll &next = i + 1 < p.size() ? p[i + 1].second : s.k;
    if (sep || d) o.push_back({sep, d});
    else if (o.empty()) continue;
    else if (o.back().first) { next += o.back().second + 1; o.pop_back(); }
    else o.push_back({0, 0});
  }
  p = o;
}

static int step(List &s) { int r = visit(s); if (r == GO) normalize(s); return r; }

static void print(const List &s) {
  printf("%lld", s.k);
  for (size_t j = s.p.size(); j-- > 0;) printf(" %d %lld", s.p[j].first, s.p[j].second);
}

int main(int argc, char **argv) {
  if (argc < 4) { puts("see the comment at the top"); return 2; }
  if (!strcmp(argv[1], "scan") && argc > 5) {
    ll T = 1LL << atoi(argv[5]);
    int none = 0;
    for (int F = atoi(argv[2]); F <= atoi(argv[4]); F += atoi(argv[3])) {
      List s{2, {{1, F}, {0, 12}}};
      ll t = 0;
      int r = GO;
      while (t < T && r == GO) { r = step(s); t++; }
      if (r == GO) none++; else printf("F = %d %s in visit %lld\n", F, r == HALT ? "halts" : "STUCK", t);
    }
    printf("%d values without a halt\n", none);
  } else if (!strcmp(argv[1], "random") && argc > 5) {
    double V0 = atof(argv[2]);
    int N = atoi(argv[3]), halts = 0;
    ll T = 1LL << atoi(argv[4]);
    mt19937_64 g(atoi(argv[5]));
    for (int i = 0; i < N; i++) {
      List s;
      double V = V0;
      for (int j = 0; j < 6; j++, V *= 2.5) s.p.push_back({0, 1 + 2 * (ll)(g() % (ll)(V + 1))});
      s.k = 2 + g() % 50;
      int r = GO;
      for (ll t = 0; t < T && r == GO; t++) r = step(s);
      halts += r == HALT;
    }
    printf("V = %g: %d of %d random lists halt\n", V0, halts, N);
  } else if (!strcmp(argv[1], "pair")) {
    int N = atoi(argv[2]);
    mt19937_64 g(atoi(argv[3]));
    for (int x = 1; x <= 9; x += 2) {
      printf("x = %d, e = 1, 3, ..., 21:", x);
      for (int e = 1; e <= 21; e += 2) {
        int h = 0;
        for (int i = 0; i < N; i++) {
          List s{2, {{1, 1}, {1, x}, {1, e}}};
          for (int j = 0; j < 3; j++) s.p.push_back({1, 201 + 2 * (ll)(g() % 100)});
          s.p.push_back({0, 100 + 2 * (ll)(g() % 25)});
          int r = GO;
          for (int t = 0; t < 3000 && r == GO; t++) r = step(s);
          h += r == HALT;
        }
        printf(" %d", h);
      }
      puts("");
    }
  } else if (!strcmp(argv[1], "print")) {
    mt19937_64 g(atoi(argv[2]));
    for (int i = 0; i < atoi(argv[3]); i++) {
      List s{1 + (ll)(g() % 8), {}};
      for (int m = g() % 9; m--;) { int a = g() % 3 == 0; s.p.push_back({a, (ll)(g() % 6)}); }
      normalize(s);
      print(s);
      int r = step(s);
      printf(" : ");
      if (r == GO) print(s); else printf("%s", r == HALT ? "HALT" : "STUCK");
      puts("");
    }
  }
}
