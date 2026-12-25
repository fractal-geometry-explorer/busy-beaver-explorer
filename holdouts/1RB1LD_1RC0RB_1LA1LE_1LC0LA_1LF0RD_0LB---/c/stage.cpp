// 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---, one stage at a time (the token rules of ../lean/Tokens.lean, exact).
//
// A stage starts when the digits are used up: A reads a 0, left of it is the list of gaps, right of it are n ones and one
// last block of 2 + 2 W ones.  One trip turns that block into W digits 0.  Read the digits as a binary number T with W bits
// (a digit d is a 1 followed by d zeros, the digit next to the head is the lowest): one trip is T - 1, and T starts at
// 2^W - 1, all ones.  The head's walks to the left put new low digits next to the head, so W grows.  Everything else only
// subtracts powers of two, and when T reaches a power it cannot subtract, its remaining bits become the new gaps.
//
// usage: g++ -O2 -o stage stage.cpp; ./stage run SECONDS [EVERY]    run, print every EVERYth stage
//                                    ./stage lists N                the lists of the first N stages, as py/stages.py
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef long long ll;

// The gap automaton of ../py/oddgap.py: next state for a gap 2 mod 6 and for a gap 5 mod 6.
static const int NEXT[9][2] = {{1, 1}, {2, 3}, {3, 2}, {4, 5}, {1, 6}, {7, 8}, {6, 6}, {5, 4}, {6, 1}};
static const int SAFE = 6;

struct Machine {
  vector<ll> gaps;     // far gap first
  ll ones = 0;         // ones right of the head when A reads a 0
  vector<uint8_t> T;   // highest bit first
  size_t top = 0;      // no 1 in T before this place
  ll width = 0;        // W
  ll even = 0;         // the one even block that can be next to the head, or 0
  size_t low = 0;      // fewest gaps left of the head in this stage so far
  ll reach = -1;       // `low` when the odd gap was gone: how far out it came
  ll wraps = 0;        // times the far end was passed (overflows)

  // T -= 2^c, or false if T < 2^c
  bool subtract(ll c) {
    ll i = (ll)T.size() - 1 - c;
    while (top < T.size() && !T[top]) top++;
    if (i < (ll)top) return false;
    while (!T[i]) T[i--] = 1;
    T[i] = 0;
    return true;
  }

  // a new block next to the head
  void put(ll block) {
    if (block % 2) {
      T.push_back(1);
      T.insert(T.end(), block / 2, 0);
      width += block / 2 + 1;
    } else {
      if (even) fail("two even blocks");
      even = block;
    }
  }

  static void fail(const char* why) {
    printf("outside the model: %s\n", why);
    exit(1);
  }

  // T cannot give 2^N any more: its bits, from the top, become gaps, and 3 times the lowest one is left as ones
  void read_off(ll N) {
    for (size_t i = top; i < T.size(); i++)
      if (T[i]) {
        ll p = (ll)T.size() - 1 - i;
        gaps.push_back(3 * (N - p) - 1);
        N = p;
      }
    ones = 3 * N;
  }

  // A reads a 0 with n ones right of it.  True: the digits are used up.  False: the head goes left, carrying `ones`.
  bool trips(ll n) {
    for (;; ) {
      while (top < T.size() && !T[top]) top++;
      if (even) {  // the trip over an even block: it splits, and the digit behind it grows by one
        ll block = even, zeros = 0;
        even = 0;
        if (top == T.size()) fail("an even block next to the last block");
        while (!T.back()) T.pop_back(), zeros++;
        T.pop_back();
        width -= zeros + 1;
        put(2 * (zeros + 1) + 1);
        for (ll i = 0; i < block / 2 - 1; i++) put(1);
        gaps.push_back(n);
        ones = 0;
        return false;
      }
      if (n && n % 3 == 0) {  // `clear`: 2^(n/3) trips give the n ones back
        ones = n;
        if (subtract(n / 3)) return false;
        read_off(n / 3);
        return true;
      }
      if (top == T.size()) {
        ones = n;
        return true;
      }
      if (gaps.empty() && n % 3 == 2) {  // the far end: n grows by 6
        ll a = (n - 2) / 3;
        if (subtract(a + 1)) {
          n += 6;
          wraps++;
          continue;
        }
        ll p = (ll)T.size() - 1 - top++;
        gaps.push_back(3 * (a - p) + 1);
        read_off(p);
        return true;
      }
      subtract(0);
      if (n == 0) {
        ones = 0;
        return false;
      }
      gaps.push_back(n - 1);
      n = 0;
    }
  }

  // the nearest gaps (up to 12, without the far one) are 2 mod 3: the odd gap is gone
  bool regular() const {
    size_t m = gaps.size();
    if (!m) return false;
    for (size_t i = m; i-- > 0 && i + 12 >= m;)
      if (gaps[i] % 3 != 2 && (i || m == 1)) return false;
    return true;
  }

  // one stage; false at a halt
  bool stage() {
    T.assign(width, 1);
    top = 0;
    wraps = 0;
    gaps.push_back(ones);
    low = gaps.size();
    reach = -1;
    ll k = 0;  // the head goes left with k ones behind it
    auto turn = [&](ll n) {
      bool done = trips(n);
      k = ones;
      return done;
    };
    for (;;) {
      if (gaps.size() < low) low = gaps.size();
      if (reach < 0 && k % 3 == 0 && !even && regular()) reach = low;
      if (gaps.empty()) {
        if (turn(k + 3)) return true;
        continue;
      }
      ll g = gaps.back();
      gaps.pop_back();
      if (g == 2) {
        k += 3;
      } else if (g > 2) {
        gaps.push_back(g - 3);
        if (turn(k + 3)) return true;
      } else if (g == 0) {
        put(k + 1);
        k = 0;
        if (!gaps.empty() && gaps.back() == 0) {
          gaps.pop_back();
        } else {
          if (!gaps.empty()) gaps.back()--;
          if (turn(0)) return true;
        }
      } else if (gaps.empty()) {
        k += 5;
      } else {  // a gap 1 and the gap behind it
        ll h = gaps.back();
        if (h == 1) return false;
        gaps.pop_back();
        if (h == 0) {
          put(k + 2);
          if (turn(0)) return true;
        } else if (h == 2) {
          put(k + 3);
          if (!gaps.empty()) gaps.back()++;
          if (turn(0)) return true;
        } else {
          gaps.push_back(h - 3);
          k += 5;
        }
      }
    }
  }

  // `Safe` of ../lean/Safe.lean: the gap (counted from the far end) at which the automaton is safe, or -1
  ll safe_at() const {
    size_t m = gaps.size();
    if (ones % 3 || !m || gaps[0] % 6 != 1) return -1;
    if (!ones) {
      if (gaps[m - 1] % 3 != 2) return -1;
      m--;
    }
    int q = 0;
    ll at = -1;
    for (size_t i = 1; i < m; i++) {
      if (gaps[i] % 3 != 2) return -1;
      q = NEXT[q][gaps[i] % 6 == 5];
      if (q == SAFE && at < 0) at = i;
    }
    return at;
  }

  void print(ll number) const {
    printf("stage %lld width %lld n %lld gaps", number, width, ones);
    for (size_t i = 0, j; i < gaps.size(); i = j) {
      for (j = i; j < gaps.size() && gaps[j] == gaps[i];) j++;
      printf(j - i > 1 ? " %lld^%zu" : " %lld", gaps[i], j - i);
    }
    puts("");
  }
};

int main(int argc, char** argv) {
  bool lists = argc == 3 && !strcmp(argv[1], "lists"), run = argc >= 3 && !strcmp(argv[1], "run");
  if (!lists && !run) return fprintf(stderr, "usage: stage run SECONDS [EVERY] | stage lists N\n"), 2;
  double limit = run ? atof(argv[2]) : 1e18;
  ll last = lists ? atoll(argv[2]) : -1, every = argc > 3 ? atoll(argv[3]) : 0;
  auto start = chrono::steady_clock::now();
  Machine m;  // stage 0: blank tape after a few steps, no gaps, last block 1^2
  ll number = 0, unsafe = 0, last_unsafe = -1, farthest = 0, margin = -1;
  for (;; number++) {
    if (lists) m.print(number);
    if (number == last || chrono::duration<double>(chrono::steady_clock::now() - start).count() > limit) break;
    ll safe = m.safe_at(), before = m.gaps.size();
    if (safe < 0) unsafe++, last_unsafe = number;
    if (!m.stage()) {
      printf("HALT in stage %lld, width %lld\n", number, m.width);
      return 0;
    }
    ll reach = m.reach;
    if (reach >= 0 && before - reach > farthest) farthest = before - reach;
    if (safe >= 0 && reach >= 0 && number >= 20 && (margin < 0 || reach - safe < margin)) margin = reach - safe;
    if (every && number % every == 0)
      printf("stage %lld: width %lld, %lld gaps, safe from gap %lld, the odd gap came to gap %lld, %lld overflows\n", number, m.width,
             before, safe, reach, m.wraps);
  }
  if (run)
    printf("no halt in %lld stages: more than 2^%lld steps, now %zu gaps\n"
           "unsafe lists: %lld, the last at stage %lld; the odd gap used up at most %lld gaps of a list; since stage 20 it stayed %lld or more from the safe place\n",
           number, m.width, m.gaps.size(), unsafe, last_unsafe, farthest, margin);
}
