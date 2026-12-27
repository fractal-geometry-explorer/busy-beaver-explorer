// How often the complete rule list (lean/Complete.lean, `next`) halts, by the size of the tape.
//
// For each size N = 2^k the program starts from lists of four random blocks (each 6 to N/2 + 5 ones), runs the rule
// list for as many left-end visits as it takes the number of ones to double (2.9 ones a visit), and counts
//   halts      runs that halt on the way
//   small <=B  visits that end with a new first block (the old one, a 2, has just vanished) of at most 124 ones and a
//              second block of at most B ones, per doubling
//
// Different starts often run into the same list later, so the runs of one size are far from independent.
//
// With `real` it follows the run from blank tape instead (blocks 7 and 2) and prints, for each doubling of the number
// of visits, how often the new first block has at most 124 ones with a second block of at most B.
//
// usage: halt_rate KMIN KMAX VISITS SEED      VISITS left-end visits are spent on each size
//        halt_rate real K                     the run from blank tape, 2^K visits
// build: g++ -O2 -o halt_rate halt_rate.cpp
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef long long ll;

static uint64_t seed;
static uint64_t rnd() {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed;
}

struct Block { ll a, h; };  // a + 1 ones, h + 1 zeros beyond

const ll FAR = 8;  // the gap left of the head when there is no finished block: only blank tape

struct Machine {
  std::vector<Block> left;  // finished blocks, nearest at the back
  std::vector<ll> right;    // blocks right of the head less one, nearest at the back

  void push(ll g) {
    if (left.empty()) left.push_back({0, 0});
    else if (g == 0) left.back().a++;
    else left.push_back({0, g - 1});
  }

  // From `D _ [] first right` to the next state of that form; false if the rule list stops on the way.
  bool visit(ll &first) {
    enum Phase { D, F, C } phase = D;
    ll g = FAR, m = first;
    bool started = false;
    for (;;) {
      if (phase == D) {
        if (left.empty() && started) { first = m; return true; }
        started = true;
        if (!left.empty() && g == 0) return false;
        if (!left.empty() && g == 1) {
          Block b = left.back();
          left.pop_back();
          right.push_back(m);
          g = b.h;
          m = b.a + 1;
          continue;
        }
        if (!left.empty() && g == 2 && m >= 3) {  // j deals at once
          ll j = m / 3;
          m %= 3;
          left.back().a += j;
          if (right.empty()) right.push_back(2 * j - 1);
          else right.back() += 2 * j;
          continue;
        }
        push(g - 2);
        phase = F;
        g = 2;
      } else if (phase == F) {
        if (m) { phase = C; g++; m--; }
        else if (right.empty()) { phase = C; g += 2; }
        else { g += 2; m = right.back(); right.pop_back(); }
      } else {
        Block b = left.back();
        ll next = 0;
        if (!right.empty()) { next = right.back() + 1; right.pop_back(); }
        if (m == 0) {
          ll n = g + 2 + next;
          left.pop_back();
          if (b.a) { right.push_back(n - 1); phase = D; g = b.h; m = b.a - 1; }
          else { push(b.h); g = 0; m = n; }
        } else if (g == 0) {
          left.pop_back();
          right.push_back(next + 1);
          phase = D;
          g = b.h;
          m += b.a - 1;
        } else if (m == 1) {
          push(g - 1);
          g = 0;
          m = next + 2;
        } else {
          right.push_back(next + 1);
          phase = D;
          g--;
          m -= 2;
        }
      }
    }
  }
};

const ll LIMIT[4] = {79, 160, 320, 640};

static int real_run(int kmax) {
  Machine x;
  x.right = {1};
  ll first = 6, e = 0;
  for (int k = 0; k <= kmax; k++) {
    ll small[4] = {0, 0, 0, 0}, least = -1;
    for (; e < 1ll << k; e++) {
      bool vanishes = first == 1;
      if (!x.visit(first)) { printf("HALT at visit %lld\n", e + 1); return 0; }
      if (vanishes && x.right.size() > 1 && first + 1 <= 124) {
        ll second = x.right.back() + 1;
        for (int i = 0; i < 4; i++) small[i] += second <= LIMIT[i];
        if (least < 0 || second < least) least = second;
      }
    }
    printf("visits to 2^%-2d  small", k);
    for (int i = 0; i < 4; i++) printf("  <=%lld: %lld", LIMIT[i], small[i]);
    printf("  least %lld\n", least);
    fflush(stdout);
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 3) return real_run(atoi(argv[2]));
  if (argc != 5) { fprintf(stderr, "usage: halt_rate KMIN KMAX VISITS SEED\n"); return 2; }
  const int kmin = atoi(argv[1]), kmax = atoi(argv[2]);
  const double visits = atof(argv[3]);
  for (int k = kmin; k <= kmax; k++) {
    seed = (atoll(argv[4]) * 64 + k) * 0x9E3779B97F4A7C15ull | 1;
    const ll n = 1ll << k;
    ll runs = 0, halts = 0, small[4] = {0, 0, 0, 0};
    double spent = 0, doublings = 0;
    while (spent < visits) {
      Machine x;
      ll b[4], sum = 0;
      for (ll &y : b) { y = 5 + rnd() % (n / 2); sum += y; }
      for (int i = 3; i > 0; i--) x.right.push_back(b[i]);
      ll first = b[0], need = (ll)(sum / 2.9), e = 0;
      for (; e < need; e++) {
        bool vanishes = first == 1;
        if (!x.visit(first)) { halts++; break; }
        if (vanishes && x.right.size() > 1 && first + 1 <= 124)
          for (int i = 0; i < 4; i++) small[i] += x.right.back() + 1 <= LIMIT[i];
      }
      runs++;
      spent += e + 1;
      doublings += (double)e / need;
    }
    printf("N = 2^%-2d  runs %-9lld halts %-7lld per doubling %.1e  small", k, runs, halts,
           -log(1 - (double)halts / runs));
    for (int i = 0; i < 4; i++) printf("  <=%lld: %.2g", LIMIT[i], small[i] / doublings);
    printf("\n");
    fflush(stdout);
  }
}
