// 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF on runs of 1s with single 0s between them, the program of lean/RunMap.lean with exact
// step counts.  A stretch of single 1s is one entry of the list, so the block at the right end costs one move, not its length.
//   g++ -O2 -march=native -o runmap runmap.cpp
//   ./runmap check STEPS                    beside the plain machine, tape for tape
//   ./runmap run SECONDS                    how far, and how many cells the block at the right end loses in each visit
//   ./runmap losses K VISITS WARM SEED LEN  one visit on made-up left parts of LEN runs: every run is drawn from the real tape
//                                           (after WARM visits) by the K runs before it, counted from the block
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <vector>
using ll = long long;
using Vec = std::vector<ll>;
using Count = std::map<ll, ll>;

struct Runs {  // nearest to the head last; r > 1: a run of r, -m: m single 1s
  Vec v;
  void push(ll r) { r == 1 ? ones(1) : v.push_back(r); }
  void ones(ll m) {
    if (m <= 0) return;
    if (!v.empty() && v.back() < 0) v.back() -= m;
    else v.push_back(-m);
  }
  ll pop() {
    if (v.empty()) return 0;
    ll t = v.back();
    if (t >= -1) v.pop_back();
    else v.back()++;
    return t > 0 ? t : 1;
  }
  ll take_ones() {
    if (v.empty() || v.back() > 0) return 0;
    ll m = -v.back();
    v.pop_back();
    return m;
  }
};

struct Sim {
  Runs L, R;
  bool f = true, halted = false;  // f: F with x cells of a run ahead;  not f: C on the last cell of a run of x
  ll x = 0, moves = 0, wall = 0;
  unsigned __int128 steps = 0;

  // B or D on the gap left of a run of r
  void arrive(bool b, ll r) {
    if (b) {
      steps++;
      ll y = L.pop();
      if (y) { R.push(r); x = y; f = false; return; }
      steps += 5;  // blank: C, A and B fill the gap, D stands on the next one
      r += 2;
    }
    ll y = L.pop();
    steps += 2;
    L.push(y + 1);
    x = r - 1;
    f = true;
  }

  void move() {
    moves++;
    if (!f) {
      ll p = x / 2;
      steps += 4 * p + 4;
      R.ones(x % 2 ? p : p - 1);
      ll y = L.pop();
      steps += x % 2 ? y : y + 1;
      return arrive((x + y) % 2, y + 3 - x % 2);
    }
    ll m = R.take_ones(), z = R.pop();
    steps += x + 1 + m / 2 * 4;
    if (m % 2) {
      if (!z) { halted = true; return; }
      steps += 3;
      L.push(x + 1);
      L.ones(m);
      x = z - 1;
      return;
    }
    if (m) { L.push(x + 1); L.ones(m - 1); x = 0; }
    f = false;
    if (z) { steps += 3; R.push(z - 1); x++; }
    else { steps += 2; wall++; x += 2; }
  }

  // The end of a visit: C on a run of 5 at the right end, behind a single 1 and the block.
  bool visit_end() const {
    size_t z = L.v.size();
    return !f && x == 5 && R.v.empty() && z > 2 && L.v[z - 1] == -1 && L.v[z - 2] > 50;
  }
  ll block() const { return L.v[L.v.size() - 2]; }
};

// The tape after 138 steps: 10 F> 111 0 111111 0 1 0 1111
static Sim start() {
  Sim s;
  s.steps = 138;
  s.L.v = {-1};
  s.R.v = {4, -1, 6};
  s.x = 3;
  return s;
}

static int check(ll limit) {
  static const char *M = "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF";
  const int mid = 4000000;
  std::vector<char> u(2 * mid), t;
  int h = mid, q = 0;
  ll n = 0;
  Sim s = start();
  for (;; s.move()) {
    if (s.halted) return puts("halt"), 1;
    for (; n < (ll)s.steps; n++) {
      const char *e = M + q * 7 + 3 * u[h];
      u[h] = e[0] - '0';
      h += e[1] == 'R' ? 1 : -1;
      q = e[2] - 'A';
    }
    if (q != (s.f ? 5 : 2)) return printf("state differs at step %lld\n", n), 1;
    if (s.moves < 3000 || s.moves % 997 == 0) {
      t.clear();
      auto put = [&](ll r) { for (ll i = 0; i < (r < 0 ? -r : 1); i++) { t.insert(t.end(), r < 0 ? 1 : r, 1); t.push_back(0); } };
      for (ll r : s.L.v) put(r);
      int head = t.size() + (s.f ? 0 : s.x - 1);
      put(s.x);
      if (!s.x) t.back() = 0;
      for (size_t k = s.R.v.size(); k--;) put(s.R.v[k]);
      for (int k = -1; k <= (int)t.size(); k++)
        if (u[h - head + k] != (k < 0 || k >= (int)t.size() ? 0 : t[k])) return printf("tape differs at step %lld\n", n), 1;
    }
    if (n >= limit) return printf("equal for %lld steps, %lld moves\n", n, s.moves), 0;
  }
}

static void print(const Count &c) {
  for (auto &p : c) printf(" %lld:%lld", p.first, p.second);
  puts("");
}

static int run(double seconds) {
  Sim s = start();
  auto t0 = std::chrono::steady_clock::now();
  Count lost;
  ll wall = 0, visits = 0, N = 0;
  double at = 1;
  while (!s.halted) {
    s.move();
    if (s.wall != wall) {
      wall = s.wall;
      if (s.visit_end()) {
        ll n = s.block(), k = N + 4 - n;
        if (++visits > 20 && lost[k]++ == 0) printf("visit %lld, step %.4g: the first to take %lld cells, block %lld\n", visits, (double)s.steps, k, n);
        N = n;
      }
    }
    if (s.moves % (1 << 20)) continue;
    double e = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (e < at && e < seconds) continue;
    at *= 2;
    printf("%.0f s: %.4g steps, %.4g moves, %lld visits, block %lld\n", e, (double)s.steps, (double)s.moves, visits, N);
    fflush(stdout);
    if (e >= seconds) break;
  }
  if (s.halted) printf("HALT at step %.0f\n", (double)s.steps);
  printf("cells taken:visits");
  print(lost);
  return 0;
}

static int losses(int K, ll V, ll warm, int seed, int len) {
  std::mt19937_64 g(seed);
  std::map<Vec, Vec> next;
  std::vector<Vec> ends;
  Sim s = start();
  for (ll wall = 0, visits = 0; visits < warm;) {
    s.move();
    if (s.wall == wall) continue;
    wall = s.wall;
    if (!s.visit_end() || ++visits <= warm / 4) continue;
    Vec o;
    size_t most = visits % (warm / 40) ? K : SIZE_MAX;
    for (size_t k = s.L.v.size() - 2; k-- && o.size() < most;) {
      ll r = s.L.v[k];
      o.insert(o.end(), r < 0 ? -r : 1, r < 0 ? 1 : r);
    }
    if ((int)o.size() < K) continue;
    ends.push_back(Vec(o.begin(), o.begin() + K));
    for (size_t k = K; k < o.size(); k++) next[Vec(o.begin() + (k - K), o.begin() + k)].push_back(o[k]);
  }
  Count lost;
  ll halts = 0, open = 0;
  for (ll v = 0; v < V; v++) {
    Vec o = ends[g() % ends.size()];
    while ((int)o.size() < len) {
      auto it = next.find(Vec(o.end() - K, o.end()));
      if (it == next.end()) break;
      o.push_back(it->second[g() % it->second.size()]);
    }
    Sim t;
    for (size_t k = o.size(); k--;) t.L.push(o[k]);
    ll N = 1000000 + (ll)(g() & 1);
    t.L.push(N);
    t.L.ones(1);
    t.f = false;
    t.x = 5;
    do t.move(); while (!t.halted && t.moves < 20000000 && !(t.wall && t.visit_end()));
    if (t.halted) halts++;
    else if (t.moves >= 20000000) open++;
    else lost[N + 4 - t.block()]++;
  }
  printf("%lld halts, %lld visits not over; cells taken:visits", halts, open);
  print(lost);
  return 0;
}

int main(int c, char **a) {
  if (c == 3 && !strcmp(a[1], "check")) return check(atoll(a[2]));
  if (c == 3 && !strcmp(a[1], "run")) return run(atof(a[2]));
  if (c == 7 && !strcmp(a[1], "losses")) return losses(atoi(a[2]), atoll(a[3]), atoll(a[4]), atoi(a[5]), atoi(a[6]));
  fprintf(stderr, "usage: runmap check STEPS | run SECONDS | losses K VISITS WARM SEED LEN\n");
  return 2;
}
