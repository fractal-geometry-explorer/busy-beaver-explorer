// The short rules of lean/Pairs.lean as a program.
//
//   ./short_rules check N        compare the rules with the machine, move by move, from N random lists
//   ./short_rules lists LO HI [PART PARTS]   one visit from every list of LO..HI cells; prints the lists that halt
//
// A list is 0^inf F>0 1^k1 0 1^k2 0 ... 1^kn 0^inf, k1..k(n-1) odd and at least 5, kn even and at least 2.  A visit ends
// when the head is back at the left end with only `11` to its left and a first run of at least 5.
//
// A configuration is the word left of the head (`left`, nearest cell last, zeros beyond), and the runs of ones to the
// right (`runs`, next run last, single zeros between).  Anchor: the head is in D on the 0 in front of the next run.
// Sweep: the head is in B on the first cell of the next run.
//
//   g++ -O2 -march=native -o short_rules short_rules.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using namespace std;

struct Conf {
  string left;
  vector<int> runs;
  bool sweep;
};

// One rule.  Returns true if the machine halts instead.
static bool rule(Conf& c) {
  string& x = c.left;
  if (!c.sweep) {
    size_t n = x.size();
    if (n < 8) x = string(16, '0') + x, n += 16;
    int& r = c.runs.back();
    if (x[n - 1] == '0') return true;
    r += 2;
    if (x[n - 2] == '1' && x[n - 3] == '0') x.resize(n - 3), x += '1';                                 // 011 -> 1
    else if (x[n - 2] == '1' && x[n - 4] == '0') x.resize(n - 4), c.runs.push_back(1);                 // 0111 -> new run
    else if (x[n - 2] == '1') x.resize(n - 4), x += "010", c.sweep = true;                             // 1111 -> 010
    else if (x[n - 3] == '1') x.resize(n - 2);                                                         // 101 -> 1
    else x.resize(n - 3), x += "11", c.sweep = true;                                                   // 001 -> 11
    return false;
  }
  int m = c.runs.back();
  c.runs.pop_back();
  bool last = c.runs.empty();
  for (int i = m % 3 ? 0 : 1; i < m / 3; i++) x += "110";
  if (m % 3 == 0) x += "1111";
  else if (m % 3 == 1) x += last ? "111" : "10";
  else x += "11";
  if (last) c.runs.push_back(0);
  c.sweep = !last && m % 3 != 2;
  return false;
}

static Conf start(const vector<int>& list) { return {string(16, '0') + "11", list, true}; }

static void print(const vector<int>& list) {
  for (size_t i = list.size(); i--;) printf(" %d", list[i]);
  puts("");
}

// ---- comparison with the machine
static const char* TABLE[6][2] = {{"1RB", "1LD"}, {"0LC", "1RC"}, {"1RA", "1RD"}, {"1LE", "0RB"}, {"---", "1LF"}, {"0LC", "0LA"}};

struct Tape {
  vector<char> t;
  int p;
  char q;
};
static Tape unfold(const Conf& c, int pad) {
  Tape a;
  a.t.assign(pad, 0);
  for (char ch : c.left) a.t.push_back(ch - '0');
  a.p = a.t.size();
  a.q = c.sweep ? 'B' : 'D';
  bool gap = !c.sweep;
  for (size_t i = c.runs.size(); i--;) {
    if (gap) a.t.push_back(0);
    a.t.insert(a.t.end(), c.runs[i], 1);
    gap = true;
  }
  a.t.insert(a.t.end(), pad, 0);
  return a;
}
static bool same(const Tape& a, const Tape& b) {  // equal up to blanks, head against head
  if (a.q != b.q) return false;
  auto at = [](const Tape& x, int i) { return i >= 0 && i < (int)x.t.size() ? x.t[i] : 0; };
  int lo = -max(a.p, b.p), hi = max(a.t.size() - a.p, b.t.size() - b.p);
  for (int i = lo; i < hi; i++)
    if (at(a, a.p + i) != at(b, b.p + i)) return false;
  return true;
}
static int check(int n) {
  mt19937 g(1);
  long rules = 0;
  int halts = 0;
  for (int k = 0; k < n; k++) {
    vector<int> list{2 + 2 * int(g() % 8)};
    for (int i = g() % 6; i--;) list.push_back(5 + 2 * (g() % 7));
    Conf c = start(list);
    Tape t = unfold(c, 1500);
    for (int i = 0; i < 300; i++, rules++) {
      bool halt = rule(c);
      Tape goal = halt ? Tape() : unfold(c, 40);
      int z = 0;
      for (;; z++) {
        const char* a = TABLE[t.q - 'A'][int(t.t[t.p])];
        if (a[0] == '-') break;
        if (z > 100000) return printf("no match from"), print(list), 1;
        t.t[t.p] = a[0] - '0';
        t.p += a[1] == 'R' ? 1 : -1;
        t.q = a[2];
        if (!halt && t.q == goal.q && same(t, goal)) break;
      }
      bool stopped = TABLE[t.q - 'A'][int(t.t[t.p])][0] == '-';
      if (stopped != halt) return printf("halt mismatch from"), print(list), 1;
      if (halt) { halts++; break; }
    }
  }
  printf("%d lists, %ld rules, all as the machine; %d halt\n", n, rules, halts);
  return 0;
}

// ---- every list
static long long lists = 0, halts = 0, longest = 0, id = 0;
static int lo, hi, part = 0, parts = 1;

static void visit(const vector<int>& list) {
  Conf c = start(list);
  lists++;
  for (long n = 1;; n++) {
    if (rule(c)) { halts++; printf("halts:"); print(list); return; }
    if (!c.sweep || c.runs.back() < 5) continue;
    size_t i = c.left.find('1');
    if (i + 2 == c.left.size() && c.left[i + 1] == '1') { if (n > longest) longest = n; return; }
  }
}
static void all(vector<int>& list, int cells) {
  if (cells >= lo && id++ % parts == part) visit(list);
  for (int o = 5; cells + o + 1 <= hi; o += 2) {
    list.push_back(o);
    all(list, cells + o + 1);
    list.pop_back();
  }
}

int main(int argc, char** argv) {
  if (argc > 2 && !strcmp(argv[1], "check")) return check(atoi(argv[2]));
  if (argc < 4 || strcmp(argv[1], "lists")) return puts("usage: short_rules check N | lists LO HI [PART PARTS]"), 1;
  lo = atoi(argv[2]), hi = atoi(argv[3]);
  if (argc > 5) part = atoi(argv[4]), parts = atoi(argv[5]);
  for (int e = 2; e <= hi; e += 2) {
    vector<int> list{e};
    all(list, e);
  }
  printf("%lld lists of %d to %d cells, %lld halt; the longest visit takes %lld rules\n", lists, lo, hi, halts, longest);
}
