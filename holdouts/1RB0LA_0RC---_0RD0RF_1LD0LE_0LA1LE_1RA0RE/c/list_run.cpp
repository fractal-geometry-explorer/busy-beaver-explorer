// The map on lists of 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE, run far (see ../py/list_map.py for the map itself).
// Runs of the entry 1 on the left are kept as one count, so a round costs a few operations at any tape size.
//
//   g++ -O2 -o list_run list_run.cpp
//   ./list_run run 1e8          rounds from blank tape; prints rounds 1, 2, 4, 8, ... with the exact step
//   ./list_run starts 600 3     every round start a, b, 3 with a, b <= 600 (last block 3, 6, or 0 for none), followed to
//                               10 times its size: how many halt, how many never finish a round
//   ./list_run random 50 20 1   random round starts of about 50 cells for 20 s (seed 1), followed to twice their size
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

struct Map {
  vector<pair<ll, ll>> w;  // left list: (an entry other than 1, how many 1s stand nearer than it); back = nearest
  ll bottom = 0;           // entries 1 below all of them; below that every entry is 0
  vector<ll> b;            // right list; back = nearest
  ll rounds = 0, twos = 0, threes = 0, least = LLONG_MAX;
  __int128 steps = 0;

  ll &ones() { return w.empty() ? bottom : w.back().second; }
  ll pop() {
    ll &m = ones();
    if (m) { m--; return 1; }
    if (w.empty()) return 0;
    ll s = w.back().first;
    w.pop_back();
    return s;
  }
  void push(ll s) {
    if (s == 1) ones()++;
    else if (s || !w.empty() || bottom) w.push_back({s, 0});
  }
  ll take() {
    if (b.empty()) return 0;
    ll x = b.back();
    b.pop_back();
    return x;
  }
  void second(ll x) {
    if (b.size() < 2) b.insert(b.begin(), 2 - b.size(), 0);
    b[b.size() - 2] += x;
  }
  bool at_start() { return w.empty() && !bottom; }
  ll size() { ll s = 0; for (ll x : b) s += x + 1; return s; }

  bool move() {  // false: the machine halts
    ll m = ones();
    if (b.empty()) b.push_back(0);
    if (m >= 2) {  // m/2 gliders at once
      ll p = m / 2;
      steps += (__int128)p * (10 + 6 * b.back()) + (__int128)3 * p * (p - 1);
      ones() = m & 1;
      b.back() += p;
      second(3 * p);
      return true;
    }
    ll t = pop(), k = pop();
    if (t == 1) {
      steps += k + 6 * b.back() + 9;
      b.back() += k;
      second(3);
      return true;
    }
    if (t >= 2) {
      steps += k + t + 8;
      if (t == 2) b.back() += 3;
      else { threes++; for (ll i = 0; i < t - 3; i++) b.push_back(0); b.push_back(3); }
      b.push_back(k);
      return true;
    }
    ll a = b.back();
    if (at_start() && !k) rounds++;
    if (a > 5) least = min(least, a);
    if (a == 2 && k) twos++;
    push(k + 1);
    steps += 3;
    for (;;) {
      ll r = take();
      if (r == 0) {
        ll x = pop();
        if (b.empty()) b.push_back(0);
        steps += 4 + 6 * b.back() + x;
        b.back() += x - 1;
        second(3);
        return true;
      }
      if (r & 1) {
        steps += 6 * (r / 2);
        ones() += r / 2;
        ll next = b.empty() ? 0 : b.back();
        if (next == 0) {
          take();
          size_t z = 0;
          while (z < b.size() && !b[z]) z++;
          b.erase(b.begin(), b.begin() + z);
          if (!b.empty() && b.back()) return false;
          steps += 4;
          push(0);
          push(2);
          take();
          continue;
        }
        steps += 5 + 6 * next;
        b.back()--;
        second(3);
        return true;
      }
      steps += 3 * r - 1;
      ones() += r / 2 - 1;
      push(0);
      push(1);
    }
  }
};

string str(__int128 x) {
  string s;
  do { s += char('0' + (int)(x % 10)); x /= 10; } while (x);
  return string(s.rbegin(), s.rend());
}

// 0: the tape grew to `times` its size; 1: halt; 2: 3,000 moves without a new round
int follow(Map &m, int times) {
  ll size = m.size(), since = 0;
  for (;;) {
    ll r = m.rounds;
    if (!m.move()) return 1;
    if (++since > 3000) return 2;
    if (m.rounds != r) since = 0;
    if (m.at_start() && m.size() > times * size) return 0;
  }
}

int main(int argc, char **argv) {
  string cmd = argc > 2 ? argv[1] : "";
  if (cmd == "run") {
    ll limit = atof(argv[2]), print = 1;
    Map m;
    m.b = {3, 3};
    m.steps = 33;
    size_t deep = 0;
    while (m.rounds < limit) {
      if (m.at_start() && m.rounds + 1 == print) {
        printf("round %lld step %s cells %lld deepest %zu least block > 5 at an opening %lld, blocks of 2: %lld, 3s: %lld |", print,
               str(m.steps).c_str(), m.size() - 1, deep, m.least == LLONG_MAX ? 0 : m.least, m.twos, m.threes);
        for (int i = m.b.size() - 1; i >= 0; i--) printf(" %lld", m.b[i]);
        puts("");
        fflush(stdout);
        print *= 2;
        m.least = LLONG_MAX;
      }
      if (!m.move()) { printf("HALT in round %lld\n", m.rounds); return 0; }
      deep = max(deep, m.w.size());
    }
  } else if (cmd == "starts") {
    ll L = atoll(argv[2]), last = argc > 3 ? atoll(argv[3]) : 0;
    map<int, array<ll, 3>> count;
    for (ll a = 1; a <= L; a++)
      for (ll b = 3; b <= L; b++) {
        Map m;
        if (last) m.b.push_back(last);
        m.b.push_back(b);
        m.b.push_back(a);
        int e = (int)log2((double)m.size());
        int r = follow(m, 10);
        count[e][r]++;
        if (r == 1) printf("halts: %lld %lld %lld\n", a, b, last);
      }
    for (auto &c : count)
      printf("cells 2^%d: %lld go on, %lld halt, %lld never finish a round\n", c.first, c.second[0], c.second[1], c.second[2]);
  } else if (cmd == "random") {
    ll L = atoll(argv[2]), n[3] = {0, 0, 0};
    double sec = atof(argv[3]);
    mt19937_64 g(atoll(argv[4]));
    auto U = [&](ll a, ll b) { return (ll)(a + g() % (b - a + 1)); };
    for (auto t = clock(); (clock() - t) / 1e6 < sec;) {
      Map m;
      int k = U(2, 3);
      if (U(0, 1)) m.b.push_back(3 * U(1, 2));
      vector<ll> cut;
      for (int i = 1; i < k; i++) cut.push_back(U(3, L - 3));
      sort(cut.begin(), cut.end());
      ll before = 0;
      for (ll x : cut) { m.b.push_back(max(3LL, x - before)); before = x; }
      m.b.push_back(max(3LL, L - before));
      n[follow(m, 2)]++;
    }
    ll all = n[0] + n[1] + n[2];
    printf("%lld random starts of %lld cells: %lld halt, %lld (%.3g) never finish a round\n", all, L, n[1], n[2], (double)n[2] / all);
  } else puts("usage: see the top of the file");
}
