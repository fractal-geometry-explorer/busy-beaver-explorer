// Levels of 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB, without the long blocks.
//
// A sample is   0^inf D> 0011111 (00111)^a X 0^inf ,   and a visit of the left end turns (a, X) into (a+1, X') where X'
// does not depend on a. So the zone (00111)^a is kept at two words here, and one visit costs only |X| steps.
// A level start is  0^inf D> 0011111 100 (10111)^b T 0^inf ; T is the tail. At the end of the first phase of the level
// X is (100)^c T with c = b+1, so the next tail is found by running X = (100)^c T, with c of the right residue.
//
//   g++ -O2 -std=c++17 -o levels levels.cpp
//   ./levels check                 the shortcuts against plain simulation
//   ./levels map TAIL...           the next tail for c = 80..83
//   ./levels units LO HI           the tails B(u) = 1001111011110 (111100)^u 1111000111, and what follows them
//   ./levels odds SEED SECONDS     tails after counters with 40 random digits
//   ./levels chain SEED SECONDS    a random walk over levels: how often each kind of level comes
//   ./levels digits J C            follow the counter (100)^C J (100111)^4 until a common tail or a halt
//   ./levels plain WORD STEPS [STATE]   plain simulation from WORD (head on its first cell), printing the level starts
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using std::map;
using std::string;
using std::vector;

static const int WRITE[6][2] = {{1, 0}, {0, 0}, {1, 1}, {1, 0}, {0, 1}, {-1, 0}};
static const int MOVE[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {1, 1}, {0, -1}};
static const int NEXT[6][2] = {{1, 4}, {2, 5}, {3, 2}, {0, 3}, {3, 4}, {-1, 1}};
enum { OK, HALT, LEVEL, ODD };

static string rep(const string& word, long n) {
  string out;
  while (n-- > 0) out += word;
  return out;
}

// digits of the counter: 1 is 11100, 0 is 100
static string digits(const string& bits) {
  string out;
  for (char c : bits) out += c == '1' ? "11100" : "100";
  return out;
}

static string binary(long v) {
  string out;
  for (; v; v /= 2) out = char('0' + v % 2) + out;
  return out;
}

// runs of at least `least` equal words of 3, 5 or 6 cells; with counts, or as "<word>" when counts are not wanted
static string fold(const string& w, int least, bool counts) {
  string out;
  for (size_t i = 0; i < w.size();) {
    bool found = false;
    for (int len : {3, 5, 6}) {
      int k = 1;
      while (i + (k + 1) * len <= w.size() && w.compare(i + k * len, len, w, i, len) == 0) k++;
      if (i + len <= w.size() && k >= least) {
        string word = w.substr(i, len);
        out += counts ? " (" + word + ")^" + std::to_string(k) + " " : "<" + word + ">";
        i += k * len;
        found = true;
        break;
      }
    }
    if (!found) out += w[i++];
  }
  return out;
}

static bool matches(const vector<unsigned char>& t, int at, const char* word) {
  for (; *word; word++, at++)
    if (t[at] != *word - '0') return false;
  return true;
}

// reads b and the tail T if a level starts at cell p
static bool level_start(const vector<unsigned char>& t, int p, int high, long& b, string& tail) {
  if (!matches(t, p, "0011111100")) return false;
  int end = p + 10;
  for (b = 0; matches(t, end, "10111"); b++) end += 5;
  tail.clear();
  for (int i = end; i <= high; i++) tail += char('0' + t[i]);
  while (!tail.empty() && tail.back() == '0') tail.pop_back();
  return true;
}

struct Visits {
  vector<unsigned char> t;
  int left, high;  // X starts at cell `left`; everything from `high` on is blank
  string tail;

  explicit Visits(const string& x) : t(4000 + 2 * x.size() + 20000, 0), left(4000), high(4000 + x.size()) {
    for (size_t i = 0; i < x.size(); i++) t[left + i] = x[i] - '0';
  }
  string x() const {
    string out;
    for (int i = left; i <= high; i++) out += char('0' + t[i]);
    while (!out.empty() && out.back() == '0') out.pop_back();
    return out;
  }
  int visit() {
    static const char ZONE[] = "00111110011100111";  // 0011111 (00111)^2
    if (left < 300) {
      t.insert(t.begin(), 4000, 0);
      left += 4000, high += 4000;
    }
    if (high + 50 >= (int)t.size()) t.resize(2 * t.size(), 0);
    const int start = left - 17, guard = t.size() - 8;
    for (int i = 0; i < 17; i++) t[start + i] = ZONE[i] - '0';
    memset(&t[start - 120], 0, 120);
    int p = start, s = 3, leftmost = start, arrivals = 0;
    while (true) {
      const int c = t[p];
      if (WRITE[s][c] < 0) return HALT;
      t[p] = WRITE[s][c];
      const int q = NEXT[s][c];
      p += MOVE[s][c];
      s = q;
      if (p > high && (high = p) >= guard) return ODD;
      if (p >= leftmost) continue;
      leftmost = p;
      if (p < start - 100) return ODD;
      if (s != 3) continue;
      arrivals++;
      long b;
      if (level_start(t, p, high, b, tail)) return LEVEL;
      if (arrivals >= 2 && matches(t, p, "00111110011100111")) {
        left = p + 17;
        if (matches(t, left, "00111")) left += 5;
        while (high > left && !t[high]) high--;
        high++;
        return OK;
      }
      if (arrivals > 40) return ODD;
    }
  }
  int level(long max_visits = 400000) {
    for (long v = 0; v < max_visits; v++) {
      const int r = visit();
      if (r != OK) return r;
    }
    return OK;
  }
};

static const char* NAMES[] = {"no end", "HALT", "", "unreadable"};
// the next tail (runs of 18 or more words folded), or what went wrong
static string next_tail(const string& x) {
  Visits v(x);
  const int r = v.level();
  return r == LEVEL ? fold(v.tail, 18, false) : NAMES[r];
}

static string tail_b(int u) { return "1001111011110" + rep("111100", u) + "1111000111"; }
static int units(const string& tail) {  // u if tail = B(u), else -1
  if (tail.size() < 23) return -1;
  const int u = (tail.size() - 23) / 6;
  return tail == tail_b(u) ? u : -1;
}

// plain simulation, no shortcut. Returns the step before the halt, or -1.
struct Start {
  long step, b;
  string tail;
};
static long plain(const string& word, long steps, int s, size_t max_levels, vector<Start>& out) {
  vector<unsigned char> t(4000000, 0);
  int p = 2000000, leftmost = p, high = p + word.size();
  for (size_t i = 0; i < word.size(); i++) t[p + i] = word[i] - '0';
  for (long n = 0; n < steps; n++) {
    const int c = t[p];
    if (WRITE[s][c] < 0) return n;
    t[p] = WRITE[s][c];
    const int q = NEXT[s][c];
    p += MOVE[s][c];
    s = q;
    if (p > high) high = p;
    if (p < 100 || p > 3999900) break;
    if (p < leftmost) {
      leftmost = p;
      Start st;
      if (s == 3 && level_start(t, p, high, st.b, st.tail) && st.b >= 3) {
        st.step = n + 1;
        out.push_back(st);
        if (out.size() >= max_levels) break;
      }
    }
  }
  return -1;
}

static int check() {
  int good = 0, bad = 0;
  // 1. next tail: the visits above against plain simulation of the whole level
  const char* tails[] = {"10011110111100111", "1001111011110111", "10011110111110111", "100111101111001",
                         "10011110111101111001111000111", "10011110111101111001", "100111101111001100111"};
  for (const char* tail : tails)
    for (int b = 60; b < 64; b++) {
      vector<Start> st;
      plain("0011111100" + rep("10111", b) + tail, 100000000, 3, 1, st);
      Visits v(rep("100", b + 1) + tail);
      (!st.empty() && v.level() == LEVEL && v.tail == st[0].tail ? good : bad)++;
    }
  printf("next tail, against plain simulation: %d agree, %d differ\n", good, bad);
  int total_bad = bad;
  // 2. the counter: (100)^c (100111)^m reaches (100)^c' [m-4 in binary] (100111)^4, and the same for the nested one
  good = bad = 0;
  for (int m : {9, 17, 40, 77, 130, 257, 300, 511, 512, 700})
    for (int c : {40, 41, 43})
      for (int nested = 0; nested < 2; nested++) {
        const string outer = nested ? rep("100", 40) + "1001111100011" : "";
        Visits v(outer + rep("100", c) + (nested ? "110111100" + rep("110011", m) + "110111" : rep("100111", m)));
        const string want = nested ? digits(binary(2 * (m + 1) - 8)) + "111100" + rep("110011", 4) + "1"
                                   : digits(binary(m - 4)) + rep("100111", 4);
        bool found = false;
        while (!found && v.visit() == OK) {
          const string x = v.x();
          size_t i = 0;
          while (x.compare(i, 3, "100") == 0) i += 3;
          if (nested) {
            if (x.compare(i, 8, "11110011") != 0) continue;
            for (i += 8; x.compare(i, 3, "100") == 0;) i += 3;
          }
          found = x.compare(i, string::npos, want) == 0;
        }
        (found ? good : bad)++;
      }
  printf("the counter shows m - 4 in binary: %d agree, %d differ\n", good, bad);
  total_bad += bad;
  // 3. the halt, by plain simulation
  const string word = "0011111" + rep("00111", 30) + rep("100", 81) +
                      digits("10001111111111111111111111011010111010") + rep("100111", 4);
  vector<Start> st;
  const long n = plain(word, 100000000, 3, 100, st);
  for (auto& e : st) printf("  step %ld: level b = %ld, tail %s\n", e.step, e.b, fold(e.tail, 4, true).c_str());
  printf("  halts after step %ld\n", n);
  const bool halt = n == 12597129 && st.size() == 2 && units(st[0].tail) == 17;
  printf("%s\n", halt && !total_bad ? "ALL OK" : "FAILED");
  return halt && !total_bad ? 0 : 1;
}

static double seconds() {
  using namespace std::chrono;
  static const auto start = steady_clock::now();
  return duration<double>(steady_clock::now() - start).count();
}

static string random_bits(std::mt19937_64& rng, int n) {
  string bits = "1";
  while ((int)bits.size() < n) bits += char('0' + (rng() & 1));
  return bits;
}

// the end of a counter with 40 random digits; kind 1 is the tail (100111)^m, kind 0 the nested counter
static string counter_end(std::mt19937_64& rng, int kind) {
  string bits = random_bits(rng, 40);
  const string zeros = rep("100", 60 + rng() % 4);
  if (kind) return zeros + digits(bits) + rep("100111", 4);
  bits.back() = '0';
  return rep("100", 60 + rng() % 4) + "11110011" + zeros + digits(bits) + "111100" + rep("110011", 4) + "1";
}

static void odds(int seed, double limit) {
  std::mt19937_64 rng(seed);
  map<string, long> seen[2];
  long n[2] = {0, 0};
  while (seconds() < limit) {
    const int kind = rng() & 1;
    n[kind]++;
    seen[kind][next_tail(counter_end(rng, kind))]++;
  }
  for (int kind = 1; kind >= 0; kind--) {
    printf("%s: %ld samples\n", kind ? "tail (100111)^m" : "nested counter", n[kind]);
    for (auto& e : seen[kind]) printf("%9ld  %s%s\n", e.second, e.first.c_str(),
                                      units(e.first) >= 0 ? ("   = B(" + std::to_string(units(e.first)) + ")").c_str() : "");
  }
}

// (100)^c T for a folded tail T, with random residues; counters are taken at their end with random digits
static string instance(std::mt19937_64& rng, const string& tail) {
  if (tail.find("<100111>") == 0) return counter_end(rng, 1);
  if (tail.find("<100>110111100<110011>") != string::npos) return counter_end(rng, 0);
  string x = rep("100", 60 + rng() % 4);
  for (size_t i = 0; i < tail.size();) {
    if (tail[i] != '<') {
      x += tail[i++];
      continue;
    }
    const size_t j = tail.find('>', i);
    x += rep(tail.substr(i + 1, j - i - 1), 60 + rng() % 4);
    i = j + 1;
  }
  return x;
}

static void chain(int seed, double limit) {
  std::mt19937_64 rng(seed);
  map<string, long> seen;
  long n = 0;
  string tail = "10011110111100111";
  for (; seconds() < limit; n++) {
    seen[tail]++;
    tail = next_tail(instance(rng, tail));
    if (tail == "HALT" || tail == "no end" || tail == "unreadable") {
      printf("%s after %ld levels\n", tail.c_str(), n);
      break;
    }
  }
  printf("%ld levels\n", n);
  for (auto& e : seen) printf("%9ld  %.4f  %s\n", e.second, (double)e.second / n, e.first.c_str());
}

int main(int argc, char** argv) {
  const string mode = argc > 1 ? argv[1] : "";
  if (mode == "check") return check();
  if (mode == "map" && argc > 2) {
    for (int i = 2; i < argc; i++)
      for (int c = 80; c < 84; c++) printf("%s c=%d -> %s\n", argv[i], c, next_tail(rep("100", c) + argv[i]).c_str());
  } else if (mode == "units" && argc == 4) {
    for (int u = atoi(argv[2]); u < atoi(argv[3]); u++) {
      map<string, int> after;
      for (int c = 100; c < 104; c++) {
        Visits v(rep("100", c) + tail_b(u));
        const string head = "1001111100011";
        if (v.level() != LEVEL || v.tail.compare(0, 13, head) != 0) {
          after["not nested"]++;
          continue;
        }
        size_t i = 13;
        while (v.tail.compare(i, 3, "100") == 0) i += 3;
        for (int outer = 100; outer < 104; outer++)
          for (int inner = 100; inner < 104; inner++)
            after[next_tail(rep("100", outer) + head + rep("100", inner) + v.tail.substr(i))]++;
      }
      printf("B(%d): %d of 64 halt; %zu other results\n", u, after["HALT"], after.size() - 1);
    }
  } else if (mode == "odds" && argc == 4) {
    odds(atoi(argv[2]), atof(argv[3]));
  } else if (mode == "chain" && argc == 4) {
    chain(atoi(argv[2]), atof(argv[3]));
  } else if (mode == "digits" && argc == 4) {
    const string tail = next_tail(rep("100", atoi(argv[3])) + digits(argv[2]) + rep("100111", 4));
    printf("%s%s\n", tail.c_str(), units(tail) >= 0 ? ("   = B(" + std::to_string(units(tail)) + ")").c_str() : "");
  } else if (mode == "plain" && argc >= 4) {
    vector<Start> st;
    const long n = plain(argv[2], (long)atof(argv[3]), argc > 4 ? argv[4][0] - 'A' : 3, 1000, st);
    for (auto& e : st) printf("step %ld: b = %ld, tail %s\n", e.step, e.b, fold(e.tail, 4, true).c_str());
    if (n >= 0) printf("halts after step %ld\n", n);
  } else {
    fprintf(stderr, "see the comment at the top of levels.cpp\n");
    return 2;
  }
}
