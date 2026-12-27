// Token simulator of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA, the C++ version of ../py/tokens.py: see there for the
// frames, the rules and the jumps, which are proved in ../lean.  Equal neighbours in the two lists are kept as one run, so
// a jump over many digits 0 is one move.  The step counts are lower bounds.
//
//   g++ -O3 -o tokens tokens.cpp -lgmpxx -lgmp && ./tokens SECONDS [STATE]
//
// It prints every reset (the word right of the head is used up, see ../py/resets.py): its name A(m) or B(m), the bit,
// whether the list of gaps is regular, whether the law of the resets names it, and the number of digit moments since
// the last reset.  With STATE it goes on from that file if it exists, and writes it every five minutes and at the end; the
// state at the reset with g gaps is kept in STATE-g.
//
//   ./tokens recover SECONDS SEED RUNS
//
// Random regular lists at the reset A(1), the only one after which the next list is not regular.  Their right end is the
// last RUNS runs of gaps 0 of the real one, 3 0^24 3 0^20 3 0^12 3 0^36 3 0^32 3 0^12 3 0^8 3 0^36 3.  It counts what
// happens up to the next regular list with m >= 2 (at most 8 resets; ! marks an irregular one).
//
//   ./tokens bits SECONDS SEED RESETS
//
// Random regular lists with the last eight runs of the real right end, from A(5): how often each pattern of changes (1) of
// the bit comes in the next RESETS resets.
#include <gmpxx.h>

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <map>
#include <random>
#include <string>
#include <vector>

typedef mpz_class Z;

struct Halt {};

// a list as runs of equal numbers, the end near the head last
struct Run {
  long value, count;
};

struct List {
  std::vector<Run> runs;
  long size = 0;

  bool empty() const { return runs.empty(); }
  long top() const { return runs.back().value; }
  long top_count() const { return runs.back().count; }
  void push(long value, long count = 1) {
    if (count <= 0) return;
    size += count;
    if (!runs.empty() && runs.back().value == value)
      runs.back().count += count;
    else
      runs.push_back({value, count});
  }
  void drop(long count) {  // of the last run
    size -= count;
    if ((runs.back().count -= count) == 0) runs.pop_back();
  }
  long pop() {
    long x = top();
    drop(1);
    return x;
  }
  long pop(long missing) { return empty() ? missing : pop(); }
  void add(long change) {  // to the last number
    long x = pop();
    push(x + change);
  }
};

static List L, R;
static long p = 0;

static void step() {
  long b = R.pop(1), x = R.pop(0);
  if (b >= 2) {
    L.push(0, p);
    L.push(b - 2);
    p = 3 + x;
    return;
  }
  long w = p ? p + 1 : 1, k = 3 + x;
  while (true) {
    if (!L.empty() && L.top() == 0) {
      w += L.top_count();
      L.drop(L.top_count());
    }
    k++;
    if (w >= 3) {
      R.push(k);
      R.push(1, (w - 1) / 2 - 1);
      k = 1;
    }
    if (w % 2 == 0) {
      R.push(k);
      if (!L.empty()) L.add(-1);
      p = 0;
      return;
    }
    if (!L.empty() && L.top() == 1) {
      L.pop();
      if (L.empty() || L.top() != 0) throw Halt();
      p = k + 1;
      return;
    }
    R.push(k);
    k = 1;
    if (L.empty() || L.top() >= 3) {
      if (!L.empty()) L.add(-3);
      p = 1;
      return;
    }
    L.pop();
    w = 1;
  }
}

static long digit(long b) { return b % 4 == 1 ? b >> 2 : -1; }
static long bits(const Z &x) { return x == 0 ? 0 : (long)mpz_sizeinbase(x.get_mpz_t(), 2); }
static Z pow2(long k) { return Z(1) << k; }

static long bits(unsigned long x) { return x ? 64 - __builtin_clzl(x) : 0; }

// x += 2^k in place, without a new number for 2^k
static void add_pow2(Z &x, long k) {
  mpz_ptr z = x.get_mpz_t();
  mp_size_t n = z->_mp_size, at = k / GMP_NUMB_BITS;
  mp_ptr limb = (mp_ptr)_mpz_realloc(z, std::max(n, at + 1) + 1);
  for (; n <= at; n++) limb[n] = 0;
  mp_limb_t carry = mpn_add_1(limb + at, limb + at, n - at, (mp_limb_t)1 << (k % GMP_NUMB_BITS));
  if (carry) limb[n++] = carry;
  z->_mp_size = n;
}
static void add_pow2(unsigned long &x, long k) { x += 1UL << k; }

// x -= 2^k in place, for x >= 2^k
static void subtract_pow2(unsigned long &x, long k) { x -= 1UL << k; }
static void subtract_pow2(Z &x, long k) {
  mpz_ptr z = x.get_mpz_t();
  mp_size_t n = z->_mp_size, at = k / GMP_NUMB_BITS;
  mpn_sub_1(z->_mp_d + at, z->_mp_d + at, n - at, (mp_limb_t)1 << (k % GMP_NUMB_BITS));
  while (n > 0 && z->_mp_d[n - 1] == 0) n--;
  z->_mp_size = n;
}

// a place in R, moving away from the head
struct Cursor {
  long run, left;  // `left` numbers of R.runs[run] are still ahead

  Cursor(long run) : run(run), left(run >= 0 ? R.runs[run].count : 0) {}
  bool end() const { return run < 0; }
  long value() const { return R.runs[run].value; }
  void skip(long count) {
    if ((left -= count) == 0) *this = Cursor(run - 1);
  }
};

// min(cap, trips that the word from i on can make before its far end matters)
static Z horizon(Cursor i, const Z &cap) {
  if (i.end() || cap <= 0) return 0;
  long d = digit(i.value());
  if (d < 0) return 0;
  i.skip(1);
  Z t = 0;
  while (!i.end()) {
    long c = digit(i.value());
    if (c < 0) break;
    if (c == 0 && i.left >= 2) {  // j pairs of digits 0
      long j = i.left / 2;
      if (d + j - 1 > bits(cap)) return cap;
      add_pow2(t, d + j);
      subtract_pow2(t, d);
      if (t >= cap) return cap;
      d += j;
      i.skip(2 * j);
      continue;
    }
    i.skip(1);
    if (i.end()) break;
    if (c > 0) {
      Z room = cap - t, q = (((room - 1) >> d) + 1) << (c - 1);
      Z s = horizon(i, q) >> (c - 1);
      t += s << d;
      return std::min(t, cap);
    }
    if (d > bits(cap)) return cap;
    add_pow2(t, d);
    if (t >= cap) return cap;
    long e = digit(i.value());
    if (e < 0) break;
    d += e + 1;
    i.skip(1);
  }
  return t;
}

static void trips(Z t);
static void trips(unsigned long t);
static void trips(unsigned long t, long shift) {
  if (bits(t) + shift < 62)
    trips(t << shift);
  else
    trips(Z(Z(t) << shift));
}
static void trips(const Z &t, long shift) { trips(Z(t << shift)); }

// t trips; false when a big t has become small, and the rest of it is still to do
template <class T>
static bool trips_loop(T &t) {
  while (t > 0) {
    if (sizeof(T) > 8 && bits(t) < 62) return false;
    long d = R.pop() >> 2;
    bool many = bits(t) > d;
    if (many && R.top() == 1 && R.top_count() >= 2) {  // j pairs of digits 0, 2^d + ... + 2^(d + j - 1) trips
      add_pow2(t, d);
      long j = std::min(R.top_count() / 2, bits(t) - 1 - d);
      subtract_pow2(t, d + j);
      R.drop(2 * j);
      R.push(4 * (d + j) + 1);
      continue;
    }
    long c = R.pop() >> 2;
    if (c == 0) {
      if (many) {
        subtract_pow2(t, d);
        R.add(4 * (d + 1));
      } else {
        t -= 1;
        R.add(4);
        R.push(1, 2 * d);
      }
    } else {
      T q = 0;
      if (many) {
        q = t >> d;
        t -= q << d;
      }
      if (t > 0) q += 1;
      trips(q, c - 1);
      R.push(4 * c + 1);
      if (t == 0) {
        R.push(4 * d + 1);
        return true;
      }
      t -= 1;
      R.push(1, 2 * d + 1);
    }
  }
  return true;
}
static void trips(unsigned long t) { trips_loop(t); }
static void trips(Z t) {
  if (!trips_loop(t)) trips(t.get_ui());
}

static Z up() {
  if (p || R.empty() || L.empty() || L.top() < 4 || digit(R.top()) < 1) return 0;
  long a = R.top() >> 2, m = L.top() >> 2;
  Cursor behind(R.runs.size() - 1);
  behind.skip(1);
  Z h = horizon(behind, (pow2(m) - 1) << (a - 1));
  m = std::min(m, bits((h >> (a - 1)) + 1) - 1);
  if (m == 0) return 0;
  R.pop();
  Z t = (pow2(m) - 1) << (a - 1);
  trips(t);
  R.push(4 * (a + m) + 1);
  L.add(-4 * m);
  return t;
}

static Z down() {
  if (p || R.size < 4 || digit(R.top()) < 2) return 0;
  long a = R.top() >> 2;
  Cursor behind(R.runs.size() - 1);
  behind.skip(1);
  Z top = pow2(a - 1), h = horizon(behind, top - 1);
  long m = top - 1 <= h ? a - 1 : a - 1 - bits(top - h - 1);
  if (m <= 0) return 0;
  R.pop();
  Z t = top - pow2(a - 1 - m);
  trips(t);
  L.push(3, m);
  R.push(4 * (a - m) + 1);
  return t;
}

static long walk() {
  size_t n = L.runs.size();
  if (p != 1 || R.size < 2 || R.top() != 1 || n < 2 || L.top() || L.top_count() != 1 || L.runs[n - 2].value != 3) return 0;
  long m = L.runs[n - 2].count;
  L.pop();
  L.drop(m);
  L.push(0);
  R.pop();
  R.add(4 * m);
  R.push(1);
  return m;
}

static bool digit_moment() {
  if (L.runs.size() > 1 || (!L.empty() && L.top()) || (L.size + p) % 4 > 1 || R.size < 2) return false;
  if (R.runs[0].count != 1 || R.runs[0].value % 4 || R.runs[0].value == 0) return false;
  for (size_t i = 1; i < R.runs.size(); i++)
    if (digit(R.runs[i].value) < 0) return false;
  return true;
}

struct Reset {
  char kind;
  long m, bit;
  bool regular;
};

static Reset reset() {
  Reset r;
  r.bit = !L.empty() && L.runs[0].value == 0 ? L.runs[0].count % 4 : 0;
  r.regular = r.bit < 2;
  for (size_t i = 0; i < L.runs.size(); i++) {
    Run x = L.runs[i];
    if (x.value ? x.value % 4 != 3 : i > 0 && x.count % 4) r.regular = false;
  }
  r.kind = p == 9 ? 'B' : 'A';
  r.m = p == 9 ? (!L.empty() && L.top() == 0 ? L.top_count() / 4 : 0) : (p - 3) / 4;
  return r;
}

static void save(const std::string &name, const Z &n, const Reset &last, long moments) {
  {
    std::ofstream f(name + ".tmp");
    f << n.get_str(62) << "\n" << p << " " << last.kind << " " << last.m << " " << last.bit << " " << last.regular << " " << moments;
    for (const List *v : {&L, &R}) {
      f << "\n" << v->runs.size();
      for (Run x : v->runs) f << " " << x.value << " " << x.count;
    }
    f << "\n";
  }
  std::rename((name + ".tmp").c_str(), name.c_str());
}

static bool load(const std::string &name, Z &n, Reset &last, long &moments) {
  std::ifstream f(name);
  std::string digits;
  if (!(f >> digits)) return false;
  n.set_str(digits, 62);
  f >> p >> last.kind >> last.m >> last.bit >> last.regular >> moments;
  for (List *v : {&L, &R}) {
    size_t runs;
    f >> runs;
    while (runs--) {
      Run x;
      f >> x.value >> x.count;
      v->push(x.value, x.count);
    }
  }
  return bool(f);
}

static std::mt19937 generator;
static long below(long n) { return (long)(generator() % n); }

// a random regular list that ends in the last `runs` runs of gaps 0 of the real right end
static void random_list(long bit, long gaps, int runs) {
  static const long right_end[] = {9, 2, 3, 8, 9, 3, 5, 6};
  L = R = List();
  L.push(0, bit);
  for (; gaps > 0; gaps--) {
    L.push(3 + 4 * std::max(0L, below(4) - 1));
    L.push(0, 4 * std::max(0L, below(6) - 2));
  }
  L.push(3);
  for (int i = runs - 1; i >= 0; i--) {
    L.push(0, 4 * right_end[i]);
    L.push(3);
  }
}

static void bit_patterns(double seconds, int seed, size_t resets) {
  generator.seed(seed);
  std::map<std::string, long> count;
  long runs = 0, broken = 0;
  clock_t t0 = clock();
  for (; double(clock() - t0) / CLOCKS_PER_SEC < seconds; runs++) {
    random_list(0, 2 + below(6), 8);
    p = 4 * 5 + 3;
    long bit = 0;
    std::string changes;
    step();
    while (changes.size() < resets) {
      up();
      down();
      walk();
      if (R.empty() && p > 3) {
        Reset r = reset();
        if (!r.regular) break;
        changes += r.bit == bit ? '0' : '1';
        bit = r.bit;
      }
      step();
    }
    if (changes.size() < resets)
      broken++;
    else
      count[changes]++;
  }
  printf("%ld runs, %ld of them with an irregular reset\n", runs, broken);
  for (auto &x : count) printf("%s %8ld\n", x.first.c_str(), x.second);
}

static void recover(double seconds, int seed, int runs) {
  generator.seed(seed);
  std::map<std::string, long> count;
  long visits = 0, halts = 0;
  clock_t t0 = clock();
  for (; double(clock() - t0) / CLOCKS_PER_SEC < seconds; visits++) {
    long b = below(2);
    random_list(b, 2 + below(5), runs);
    p = 7;
    std::string way = "bit " + std::to_string(b) + ": A(1)";
    try {
      step();
      for (long moves = 0, resets = 0; resets < 8; moves++) {
        if (moves == 300000) {
          way += " cut off";
          break;
        }
        up();
        down();
        walk();
        if (R.empty() && p > 3) {
          Reset r = reset();
          way += std::string(" ") + r.kind + "(" + std::to_string(r.m) + ")" + (r.regular ? "" : "!");
          if (r.regular && r.m >= 2) break;
          resets++;
        }
        step();
      }
    } catch (Halt &) {
      way += " HALT";
      halts++;
    }
    count[way]++;
  }
  printf("%ld visits to A(1), %ld halts\n", visits, halts);
  std::vector<std::pair<long, std::string>> order;
  for (auto &x : count) order.push_back({-x.second, x.first});
  std::sort(order.begin(), order.end());
  for (auto &x : order) printf("%8ld  %s\n", -x.first, x.second.c_str());
}

int main(int argc, char **argv) {
  if (argc > 4 && std::string(argv[1]) == "recover") {
    recover(atof(argv[2]), atoi(argv[3]), std::min(8, atoi(argv[4])));
    return 0;
  }
  if (argc > 4 && std::string(argv[1]) == "bits") {
    bit_patterns(atof(argv[2]), atoi(argv[3]), atoi(argv[4]));
    return 0;
  }
  double seconds = argc > 1 ? atof(argv[1]) : 60, saved = 0;
  std::string state = argc > 2 ? argv[2] : "";
  clock_t t0 = clock();
  Z n = 0;
  long moments = 0;
  Reset last = {'-', 0, 0, false};
  if (!state.empty() && load(state, n, last, moments)) printf("going on after more than 2^%ld steps\n", bits(n) - 1);
  try {
    for (long moves = 0;; moves++) {
      if (moves % 256 == 0) {
        double now = double(clock() - t0) / CLOCKS_PER_SEC;
        if (now > seconds) break;
        if (!state.empty() && now > saved + 300) {
          save(state, n, last, moments);
          saved = now;
        }
      }
      n += 4 * up();
      n += 4 * down();
      n += walk();
      if (R.empty() && p > 3) {
        Reset r = reset();
        bool law = last.regular && last.m >= 2, right = false;
        if (law && last.kind == 'A') right = last.bit ? r.kind == 'A' && r.m == last.m - 1 : r.kind == 'B' && r.m == last.m;
        if (law && last.kind == 'B') right = last.bit ? r.kind == 'B' && r.m == last.m : r.kind == 'A' && r.m == last.m + 2;
        printf("%c(%ld) bit %ld  %s  %s  %6ld gaps, %ld digit moments before it, more than 2^%ld steps\n", r.kind, r.m, r.bit,
               r.regular ? "regular" : "NOT regular", !law ? "" : right ? "as the law says" : "NOT the law", L.size, moments,
               bits(n) - 1);
        fflush(stdout);
        last = r;
        moments = 0;
        if (!state.empty() && L.size > 10000) save(state + "-" + std::to_string(L.size), n, last, moments);
      } else if (digit_moment()) {
        moments++;
      }
      step();
      n += 1;
    }
  } catch (Halt &) {
    printf("HALT after more than 2^%ld steps\n", bits(n) - 1);
    return 0;
  }
  if (!state.empty()) save(state, n, last, moments);
  printf("no halt in 2^%ld steps\n", bits(n) - 1);
}
