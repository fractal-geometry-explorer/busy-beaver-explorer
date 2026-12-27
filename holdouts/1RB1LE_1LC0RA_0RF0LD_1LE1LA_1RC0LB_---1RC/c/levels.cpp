// The run one level at a time, on small numbers: the fast version of py/levels.py (read that first).
//
// A number is N = (y * 2^E + r) / K with E = I - 62 and an odd K; y and r are 128-bit integers.  Every growth is checked: a level that
// does not fit throws Skip, is printed ("skip LEVEL START"), and is redone exactly by py/levels_far.py.
//
//   g++ -O3 -march=native -fwrapv -o levels levels.cpp
//   ./levels each A B    for every odd level A <= I < B from its normal start: "I next-level next-start closest" (compared with py/levels.py)
//   ./levels run A B     the run itself, from the normal start of level A to the first normal start at a level >= B
//   ./levels hunt A B    every odd level from its normal start, for a halt only: at an even level i a halt after T rounds needs 2^T | i + 2,
//                        so other levels are left early; prints the closest a - b that respect this
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef __int128 Big; typedef long long ll; typedef unsigned long long ull;
static const int GUARD = 62;
struct Skip { int why; };

static inline int bits(Big a) {
  if (a < 0) a = -a;
  ull h = (ull)(a >> 64), l = (ull)a;
  return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0;
}
static inline Big shl(Big a, int k) { if (bits(a) + k > 124) throw Skip{1}; return a << k; }
static inline Big mul(Big a, Big b) { if (bits(a) + bits(b) > 124) throw Skip{2}; return a * b; }
static Big gcd(Big a, Big b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { Big t = a % b; a = b; b = t; } return a; }

struct Num { Big y, r; };
static inline int cmp(const Num &a, const Num &b) { if (a.y != b.y) return a.y < b.y ? -1 : 1; return a.r < b.r ? -1 : a.r > b.r; }

// the start of level i + 1 after an even level i that ends in x = 0
static ll normal(ll i) { ll q = 0; while (i + q + 8 > (8LL << q)) q++; return (8LL << q) - i - 3; }

struct Level {
  ll I, E; Big K;
  bool halt; ll at; int step, rounds, nearT; ll near;

  Num twice(const Num &a, ll n) {                          // a * 2^n
    if (n >= E - 8 && n > 64) {
      if (a.y) throw Skip{3};
      ll k = n - E;
      if (k > 120) throw Skip{5};
      if (k >= 0) return {shl(a.r, (int)k), 0};
      if (a.r & (((Big)1 << -k) - 1)) throw Skip{4};
      return {a.r >> -k, 0};
    }
    if (n > 120) throw Skip{6};
    return {a.y ? shl(a.y, (int)n) : 0, a.r ? shl(a.r, (int)n) : 0};
  }

  int leap(Num &a, Num &b) {                               // all doublings until a >= b
    int total = 0;
    for (int turn = 0; cmp(a, b) < 0; turn++) {
      if (turn == 8) throw Skip{8};
      Num a2 = {a.y, a.r + 2 * K};
      ll n = (b.y ? E + bits(b.y) : bits(b.r + 2 * K)) - (a2.y ? E + bits(a2.y) : bits(a2.r)) + 1;
      if (n < 1) n = 1;
      Num P, room;
      for (;; n--) {
        if (n <= 0) throw Skip{7};
        P = twice(a2, n); room = {b.y + a2.y, b.r + a2.r + n * K};
        if (cmp(P, room) <= 0) break;
      }
      a = {P.y, P.r - 2 * K}; b = {room.y - P.y, room.r - P.r};
      total += n > 1000 ? 1000000 : (int)n;
    }
    return total;
  }

  static bool wide(const Num &a) { return bits(a.r) > 118 || bits(a.y) > 118; }

  // from the start s of the odd level I to the next odd level, whose start goes to `start`; 0 if the machine halts or (hunting) cannot
  ll go(ll I_, ll s, bool hunting, ll &start) {
    I = I_; E = I - GUARD; K = 3; halt = false; near = -1; nearT = rounds = 0;
    const int D0 = GUARD + 2;                              // 2^(I+2) = 2^D0 * 2^E
    Num b;
    ll W = 3 * s + 8 + I;
    if (I + 1 < 3 * s) {
      ll t = (E + 1) / 2; int k = (int)(2 * t - E);
      if (k + bits(W) > GUARD - 4) throw Skip{9};
      b = {K * ((Big)1 << D0) + ((Big)W << k), -(Big)(8 + I) - K * (Big)(4 + I)};
    } else b = {K * ((Big)1 << D0), K * (Big)(s - 4 - I)};
    ll i = I; int even = 0;
    while (true) {
      if (wide(b)) throw Skip{17};
      while (cmp({shl(K, (int)(i + 3 - E)), 0}, {b.y, b.r + K * (Big)(5 + i)}) <= 0) i++;
      Big D = K << (int)(i + 2 - E);
      Num x = {2 * D - b.y, -K * (Big)(8 + 2 * i) - b.r}, v = {b.y - D, b.r + K * (Big)(4 + i)};
      if (i > I && (i & 1) && v.y == 0) {
        if (v.r % K || v.r <= 0 || v.r / K > 8 * (Big)i) throw Skip{10};
        start = (ll)(v.r / K); return i;
      }
      if (!(i & 1)) {
        if (hunting && even && ((i + 2) & ((1LL << (even > 62 ? 62 : even)) - 1))) return 0;
        ll P = 2; while (P < 2 * i + 8) P *= 2;
        if ((x.r & (P - 1)) == 0 && (x.y > 0 || (x.y == 0 && x.r >= 0))) { start = normal(i); return i + 1; }
        even++;
      }
      if (++rounds > 4000) throw Skip{11};
      Num a = {0, 2 * K};
      struct Seen { Num a, b; int count; } seen[40]; int kept = 0, count = 0;
      for (int r = 0;;) {
        if (wide(a) || wide(b)) throw Skip{17};
        int n = leap(a, b);
        Num d = {a.y - b.y, a.r - b.r};
        if (d.y == 0) {
          if (d.r == 0) { halt = true; at = i; step = r; return 0; }
          if (d.r % K == 0) { Big z = d.r / K; if (z < ((Big)1 << 62) && (near < 0 || (ll)z < near)) { near = (ll)z; nearT = even; } }
        }
        d.r -= K;
        if (d.r & 1) {                                     // the rest is odd: B, and back to A(2, b)
          Num c = {b.y, b.r + K}, e = {0, 2 * K};
          b = d; leap(e, b);
          if (wide(e) || wide(c)) throw Skip{17};
          if (cmp(e, b) == 0) b = {4 * e.y + 2 * c.y, 4 * e.r + 2 * c.r + 6 * K};
          else b = {2 * e.y + 2 * c.y, 2 * e.r + 2 * c.r + 2 * K};
          break;
        }
        a = {d.y, d.r + 2 * K}; b = {2 * b.y, 2 * b.r + 2 * K};
        if (++r > 3000) throw Skip{12};
        if (r == 1) kept = count = 0; else count += n + 1;
        if (a.y && E > 200) {
          int h = kept - 1;
          while (h >= 0 && (seen[h].a.y != a.y || seen[h].b.y != b.y)) h--;
          if (h >= 0) {                                    // a cycle of the large parts: jump
            int m = count - seen[h].count;
            if (m > 30) throw Skip{13};
            Num a0 = seen[h].a, b0 = seen[h].b, A = a0, B = b0;
            Big q1 = ((Big)1 << m) - 1, q2 = q1 * q1, al = 0, be = 1;
            for (int z = h; z < kept; z++) {
              int w = leap(A, B);
              for (; w; w--) { Big u = be - al; al = 2 * al; be = u; }
              Big u = al - be; be = 2 * be; al = u;
              Num A1 = {A.y - B.y, A.r - B.r + K}; B = {2 * B.y, 2 * B.r + 2 * K}; A = A1;
            }
            Big total = a.r + b.r, grow = total - a0.r - b0.r, H = mul(al, grow), G = a.r - mul(q1 + 1, a0.r) + H;
            Big Cc = -mul(H, q1), Bb = -(mul(G, q1) + H), Aa = mul(a.r, q2) - Bb;      // times q2: a.r = A 2^(mt) + B + C t
            if (Aa == 0) throw Skip{14};
            ll t = (E + m - 1) / m; int k = (int)(m * t - E);
            if (bits(Aa) + k <= bits(mul(a.y, q2)) - 6) {
              Big top = Aa << k, sum = mul(total, q2) + mul(mul(grow, q2), t), ar = Bb + mul(Cc, t);
              a = {mul(a.y, q2) + top, ar}; b = {mul(b.y, q2) - top, sum - ar}; K = mul(K, q2);
              Big g = gcd(K, gcd(gcd(a.y, b.y), gcd(a.r, b.r)));
              if (g > 1) { a.y /= g; b.y /= g; a.r /= g; b.r /= g; K /= g; }
              if (bits(K) > 55) throw Skip{16};
              kept = count = 0;
              continue;
            }
            if (r > 200) throw Skip{15};                   // the small parts are too large already: go on one by one
          }
        }
        if (kept == 40) { memmove(seen, seen + 1, 39 * sizeof(Seen)); kept--; }
        seen[kept++] = {a, b, count};
      }
    }
  }
};

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: levels each|run|hunt A B\n"); return 1; }
  char mode = argv[1][0]; ll A = atoll(argv[2]) | 1, B = atoll(argv[3]);
  Level L; ll count = 0, skipped = 0, next = 0;
  // from log2(level) >= 7 on, normal starts are short (3s <= I) between 1.5 * 2^k and 2^(k+1) - 60
  auto past = [](ll I) { return ((2LL << (63 - __builtin_clzll(I))) - 60) | 1; };
  if (mode == 'r') {
    ll I = A, s = normal(I - 1), unusual = 0; int most = 0;
    while (I < B || s != normal(I - 1)) {
      ll usual = normal(I - 1);
      if (I < A + 400 && s == usual) printf("n %lld\n", I);                            // where chunks of a run can be joined
      if (s > 0 && 3 * s <= I) { ll t = past(I); I = s == usual && t > I && t <= B ? t : I + 2; s = normal(I - 1); continue; }
      unusual += s != usual; count++;
      try {
        ll J = L.go(I, s, false, next);
        if (L.halt) { printf("HALT %lld %lld at level %lld\n", I, s, L.at); return 0; }
        if (J != I + 2) printf("level %lld -> %lld\n", I, J);
        I = J; s = next; if (L.rounds > most) most = L.rounds;
      } catch (Skip e) { printf("skip %lld %lld\n", I, s); skipped++; I += 2; s = normal(I - 1); }
    }
    printf("# run %lld .. %lld, long levels %lld, skipped %lld, unusual starts %lld, most rounds %d\n", A, I, count, skipped, unusual, most);
    return 0;
  }
  double weight = 0; ll close = 0;
  for (ll I = A; I < B; I += 2) {
    ll s = normal(I - 1);
    if (3 * s <= I) { if (mode == 'h' && past(I) > I) I = past(I) - 2; continue; }
    count++;
    try {
      ll J = L.go(I, s, mode == 'h', next);
      if (L.halt) printf("HALT %lld %lld at level %lld\n", I, s, L.at);
      if (mode == 'e') printf("%lld %lld %lld %lld\n", I, J, next, L.near);
      if (mode == 'h' && L.near >= 0 && L.near < I) { close++; weight += (double)(1LL << L.nearT) / I; }
    } catch (Skip e) { skipped++; if (mode == 'e') printf("skip %lld\n", I); }
  }
  printf("# levels %lld .. %lld: long %lld, skipped %lld", A, B, count, skipped);
  if (mode == 'h') printf(", with a - b < I: %lld, sum of 2^T / I over them: %.5f", close, weight);
  printf("\n");
}
