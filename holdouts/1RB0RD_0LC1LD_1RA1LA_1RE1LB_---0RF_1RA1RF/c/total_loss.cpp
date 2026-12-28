// How many cells can a tape of n cells take from the block at the right end of 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF, over all
// later visits together?  The moves are those of runmap.cpp.  A tape starts at the end of a visit: LEFT, 0, the block, 0 1 0 11111 with
// C on its last cell.
//   g++ -O2 -march=native -o total_loss total_loss.cpp
//   ./total_loss words CELLS        repeated words of up to CELLS cells: the largest loss per cell
//   ./total_loss all CELLS          every left part of up to CELLS cells: the largest loss for each length, and whether a block of
//                                   n/4 + 6 or n/4 + 7 cells ever ends in a halt
//   ./total_loss tape RUN...        one left part, the run next to the block last
//   ./total_loss ratio SECONDS      the real run: the first visit with 11 * block > 3 * left part + 11000, and the last without
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using ll = long long;
using Vec = std::vector<ll>;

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


// Largest net loss of a block of N cells within `moves` moves (a gain of 4 a visit counts against it); N if the machine halts.
static ll loss(const Vec &left, ll N, ll moves) {
  Sim s;
  for (ll r : left) s.L.push(r);
  s.L.push(N);
  s.L.ones(1);
  s.f = false;
  s.x = 5;
  ll worst = 0;
  for (ll wall = 0; s.moves < moves;) {
    s.move();
    if (s.halted) return N;
    if (s.wall == wall) continue;
    wall = s.wall;
    if (s.visit_end()) worst = std::max(worst, N - s.block());
  }
  return worst;
}
static ll loss(const Vec &left, ll moves) { return std::max(loss(left, 1000000, moves), loss(left, 1000001, moves)); }

static ll cells(const Vec &v) {
  ll n = 0;
  for (ll r : v) n += r + 1;
  return n;
}
static void show(const Vec &v) {
  for (ll r : v) printf(" %lld", r);
  puts("");
}
template <class F> static void lists(ll most, Vec &v, F &&f) {
  f(v);
  for (ll r = 1; r + 1 <= most; r++) {
    v.push_back(r);
    lists(most - r - 1, v, f);
    v.pop_back();
  }
}

static int words(ll most) {
  static const Vec ends[] = {{1, 2}, {}, {1}, {3, 2}, {2, 1}};
  std::vector<std::pair<double, Vec>> top;
  Vec v;
  lists(most, v, [&](const Vec &u) {
    if (u.empty()) return;
    for (size_t p = 1; p < u.size(); p++) {  // one word for each cycle, no repetitions
      Vec w(u.begin() + p, u.end());
      w.insert(w.end(), u.begin(), u.begin() + p);
      if (w <= u) return;
    }
    ll n = cells(u), copies = 500 / n, most = 0;
    for (const Vec &e : ends) {
      Vec left;
      for (ll i = 0; i < copies; i++) left.insert(left.end(), u.begin(), u.end());
      left.insert(left.end(), e.begin(), e.end());
      most = std::max(most, loss(left, 60000));
    }
    top.push_back({(double)most / (copies * n), u});
  });
  std::sort(top.rbegin(), top.rend());
  printf("%zu words\n", top.size());
  for (size_t i = 0; i < top.size() && i < 12; i++) printf("%.4f:", top[i].first), show(top[i].second);
  return 0;
}

static int all(ll most) {
  std::vector<std::pair<ll, Vec>> best(most + 1, {-1, {}});
  std::vector<ll> halts(most + 1);
  Vec v;
  lists(most, v, [&](const Vec &left) {
    ll n = cells(left), d = loss(left, 1500);
    if (d > best[n].first) best[n] = {d, left};
    for (ll N : {n / 4 + 6, n / 4 + 7}) halts[n] += loss(left, N, 3000) == N;
  });
  for (ll n = 0; n <= most; n++) printf("%lld cells: %lld lost, %lld halts;", n, best[n].first, halts[n]), show(best[n].second);
  return 0;
}

static int ratio(double seconds) {
  Sim s = start();
  auto t0 = std::chrono::steady_clock::now();
  ll wall = 0, visits = 0, first = 0, last = 0;
  double at = 0;
  for (;;) {
    s.move();
    if (s.wall == wall) continue;
    wall = s.wall;
    if (!s.visit_end() || ++visits % 100) continue;
    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > seconds) break;
    ll n = 0;
    for (size_t k = 0; k + 2 < s.L.v.size(); k++) n += s.L.v[k] < 0 ? -2 * s.L.v[k] : s.L.v[k] + 1;
    if (11 * s.block() > 3 * n + 11000) { if (!first) first = visits, printf("visit %lld, step %.4g, move %lld: block %lld, left part %lld\n", visits, (double)s.steps, s.moves, s.block(), n); }
    else last = visits;
    if (visits >= at) printf("visit %lld, step %.4g: ratio %.4f\n", visits, (double)s.steps, (double)s.block() / n), at = 2.0 * visits;
  }
  printf("last visit without: %lld (every 100th looked at, %lld visits)\n", last, visits);
  return 0;
}

int main(int c, char **a) {
  std::string m = c > 2 ? a[1] : "";
  if (m == "words") return words(atoll(a[2]));
  if (m == "all") return all(atoll(a[2]));
  if (m == "ratio") return ratio(atof(a[2]));
  if (m == "tape") {
    Vec v;
    for (int i = 2; i < c; i++) v.push_back(atoll(a[i]));
    return printf("%lld cells take %lld\n", cells(v), loss(v, 300000)), 0;
  }
  fprintf(stderr, "usage: total_loss words CELLS | all CELLS | tape RUN... | ratio SECONDS\n");
  return 2;
}
