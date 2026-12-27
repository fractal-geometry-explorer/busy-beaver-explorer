// Any list behind the front: random tests of the fourteen rules on lists (lean/Lists.lean).
//   anylist far SEED LISTS B RULES   front of the phases with N in [B, 3B), a random list behind N; counts the lists that halt
//   anylist row SEED LISTS           I = 1..7 words 6 in front of a random list; counts what one pass brings back, and the words it eats
// g++ -O2 -o anylist anylist.cpp
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
typedef vector<int> List;  // the entry nearest the head is the last one

static int pop(List &s) {
  if (s.empty()) return 0;
  int a = s.back();
  s.pop_back();
  return a;
}
static void add(List &s, int k) {
  if (s.empty()) s.push_back(k);
  else s.back() += k;
}
static void zeros(List &s, int k) { while (k--) s.push_back(0); }

struct Conf {
  char q;
  List l, r;
  bool step() {  // false: the machine halts
    if (q == 'A') {
      if (int a = pop(r)) { add(l, a - 1); l.push_back(1); return true; }
      int b = pop(r);
      add(l, 1);
      if (b) { r.push_back(b - 1); zeros(r, 1); q = 'E'; }
      else { add(r, 1); q = 'C'; }
      return true;
    }
    int a = pop(l);
    if (q == 'E') {
      if (a == 0) { add(l, 1); q = 'A'; }
      else if (a == 1) { add(l, 1); add(r, 1); q = 'A'; }
      else if (a == 2) { add(l, 1); zeros(r, 2); }
      else { l.push_back(a - 2); r.push_back(1); q = 'A'; }
      return true;
    }
    switch (a) {
      case 0: return false;
      case 1: add(r, 2); q = 'E'; break;
      case 2: add(r, 3); break;
      case 3: add(l, 2); add(r, 1); zeros(r, 1); q = 'E'; break;
      case 4: add(l, 1); add(r, 2); r.push_back(1); q = 'A'; break;
      case 5: add(l, 1); add(r, 2); zeros(r, 3); q = 'E'; break;
      case 6: add(l, 1); add(r, 1); zeros(r, 5); q = 'E'; break;
      default: l.push_back(a - 6); add(r, 1); r.push_back(4);
    }
    return true;
  }
};

static string show(const List &r) {
  string s;
  for (int i = (int)r.size() - 1; i >= 0;) {
    int j = i;
    while (j >= 0 && r[j] == r[i]) j--;
    s += to_string(r[i]) + (i - j > 1 ? "^" + to_string(i - j) : "") + " ";
    i = j;
  }
  return s;
}
static int words(const List &r, int below) {  // entries 6 directly under the top `below` ones
  int j = (int)r.size() - below, k = 0;
  while (j - k > 0 && r[j - k - 1] == 6) k++;
  return k;
}
static mt19937_64 rnd;
static int upto(int n) { return rnd() % n; }

static void far(long lists, int B, long rules) {
  long halts = 0;
  for (long n = 0; n < lists; n++) {
    List x = {0, 0, 0, 6, 4, 5};
    int N = B + upto(2 * B), front = upto(7);
    if (front) {
      for (int k = max(3, B / 6) + upto(max(3, B / 6)); k--;) x.push_back(6);
      x.push_back(4);
      if (front > 3) x.push_back(4);
      for (int k = (front - 1) % 3; k--;) x.push_back(6);
    }
    zeros(x, 2);
    x.push_back(N);
    bool plain = upto(2);  // plain: numbers below 16; otherwise also rows of 6, rows of 5 and 0 0
    for (int i = 1 + upto(12); i--;) {
      int t = plain ? 0 : upto(8);
      if (t < 3) x.push_back(upto(16));
      else if (t < 6) for (int k = 1 + upto(12); k--;) x.push_back(6);
      else if (t == 6) zeros(x, 2);
      else for (int k = 1 + upto(8); k--;) x.push_back(5);
    }
    Conf c{'E', {1}, List(x.rbegin(), x.rend())};
    string start = show(c.r);
    for (long s = 0; s < rules; s++)
      if (!c.step()) {
        if (halts++ < 10) printf("halts after %ld rules: %s\n", s, start.c_str());
        break;
      }
  }
  printf("N from %d: %ld lists, %ld halts\n", B, lists, halts);
}

static void row(long lists) {
  const int BIG = 1000000;
  for (int I = 1; I <= 7; I++) {
    map<tuple<char, int, int>, long> back;  // state, what the neighbour gained, zeros in front
    map<int, long> eaten;
    for (long n = 0; n < lists; n++) {
      List r;
      int mode = upto(4);
      for (int i = upto(mode == 3 ? 25 : 9); i--;) {
        int t = upto(8);
        r.push_back(mode == 0 ? upto(4) : mode == 1 ? upto(16) : t < 2 ? upto(14) : t < 4 ? 6 : t < 6 ? 5 : t == 6 ? 4 : 0);
      }
      for (int pass = 0; pass < 4; pass++) {  // the next pass meets what this one left, with the row set to I again
        while (words(r, 0) > I) r.pop_back();
        while (words(r, 0) < I) r.push_back(6);
        Conf c{'A', {BIG, 1}, r};
        long s = 0;
        while (!(c.q != 'A' && c.l.size() == 1) && s++ < 200000)
          if (!c.step()) { puts("halt inside a pass"); exit(1); }
        if (s > 200000) { back[{'?', 0, 0}]++; break; }
        int z = 0;
        while (z < (int)c.r.size() && !c.r[c.r.size() - 1 - z]) z++;
        back[{c.q, c.l[0] - BIG, z}]++;
        eaten[I - words(c.r, z)]++;
        if (z != 3) break;
        r = List(c.r.begin(), c.r.end() - z);
      }
    }
    printf("I = %d:", I);
    int k = 0;
    for (auto &b : back) if (k++ < 6) printf(" (%c, +%d, %d zeros) %ld", get<0>(b.first), get<1>(b.first), get<2>(b.first), b.second);
    printf("%s | kinds %zu | words eaten", back.size() > 6 ? " ..." : "", back.size());
    for (auto &e : eaten) if (e.first > 0) printf(" %d: %ld", e.first, e.second);
    puts("");
  }
}

int main(int argc, char **argv) {
  string mode = argc > 1 ? argv[1] : "";
  if (argc > 2) rnd.seed(atol(argv[2]));
  if (mode == "far" && argc == 6) far(atol(argv[3]), atoi(argv[4]), atol(argv[5]));
  else if (mode == "row" && argc == 4) row(atol(argv[3]));
  else { fprintf(stderr, "anylist far SEED LISTS B RULES | anylist row SEED LISTS\n"); return 2; }
}
