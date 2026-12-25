// The stages a word must pass before the machine halts (../STACK.md, "What a halt needs").
//   g++ -O2 -std=c++17 -o stages stages.cpp
//   ./stages word 5 3141444341434343114444141   one word, trip by trip, to its halt or until it is used up
//   ./stages pairs L r m                        every c = 1..5 followed by L pairs 13 / 14 (share r of m)
//   ./stages random KIND LO HI SEED SECONDS     random words of LO to HI entries; KIND = 134, wall (every 4 after a 1)
//                                               or pairs (LO to HI pairs)
//   ./stages real SECONDS                       the blank-tape run (2 1 3, then blank)
// Except in `real`, a word has no right end: a trip that reaches its end leaves it for good, so the result holds
// whatever stands to the right. A word is followed until it halts or is used up.
// The program stops with an error if a 0 0 or 0 2 ever appears without the earlier stage that the argument requires.
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <random>
#include <string>
#include <vector>
typedef std::vector<unsigned char> V;

// Counts of neighbouring entries that matter, and of the arrivals that make a halt possible.
long n22, n02, neven0, nstage1, n00, ntrips;

static void block(V &o, int x, int &p) {  // what a run entry x becomes, with p pending from the left
  if (x == 1) { p += 3; return; }
  size_t s = o.size();
  if (x % 2 == 0) o.insert(o.end(), x / 2, 1);
  else { o.push_back(2); o.insert(o.end(), (x - 3) / 2, 1); }
  o[s] += p; p = 2;
}

enum End { MOVED, HALTS, USED_UP };
static End trip(V &v, V &o, bool blank) {
  if (blank) v.insert(v.end(), 4, 0);
  size_t n = v.size(), i = 1; int p = 0, x = v[0]; bool stopped = false;
  o.clear(); ntrips++;
  while (i < n) {
    int q = v[i++];
    if (q == 1) {                        // a pair 1 u is crossed
      block(o, x, p);
      if (i == n) break;
      x = v[i++] + 1; continue;
    }
    if (q >= 2) {                        // stop on q
      if (q == 2 && x == 1 && p > 0 && p % 2 == 0) nstage1++;
      block(o, x, p); o.push_back(1 + p); o.push_back(q - 2); stopped = true; break;
    }
    if (i == n) break;
    q = v[i++];
    if (q >= 1) { block(o, x + 3, p); o.push_back(q); stopped = true; break; }
    if (i == n) break;
    if (v[i] >= 1) return HALTS;
    i++; block(o, x + 1, p); o.push_back(1 + p); stopped = true; break;
  }
  if (stopped) o.insert(o.end(), v.begin() + i, v.end());
  if (blank) while (!o.empty() && !o.back()) o.pop_back();
  v.swap(o);
  return v.empty() ? USED_UP : MOVED;
}

static bool run(V v, bool show, long &length) {  // true = halts
  static V o; bool s22 = false, s02 = false, s1 = false;
  for (length = 1;; length++) {
    long before = nstage1; End e = trip(v, o, false);
    if (nstage1 > before && !s02) { puts("ERROR: first stage without 0 2"); exit(1); }
    s1 |= nstage1 > before;
    if (e == HALTS) { if (!s1) { puts("ERROR: halt without the first stage"); exit(1); } return true; }
    if (e == USED_UP) return false;
    for (size_t i = 0; i + 1 < v.size(); i++) if (v[i] % 2 == 0) {
      int a = v[i], b = v[i + 1];
      if (a == 2 && b == 2) {
        n22++; if (show && !s22) printf("trip %ld: first 2 2\n", length);
        s22 = true; }
      if (a == 0 && b == 2) { n02++; if (!s22) { puts("ERROR: 0 2 without 2 2"); exit(1); }
        if (show && !s02) printf("trip %ld: first 0 2\n", length);
        s02 = true; }
      if (b == 0 && i > 0) { neven0++; if (a == 0) n00++; if (!s1) { puts("ERROR: even entry before 0 without the first stage"); exit(1); }
        if (show) printf("trip %ld: %d before a 0\n", length, a); }
    }
  }
}

static void report(const char *what, long words, long halts, long longest) {
  printf("%s: %ld words, %ld trips, longest %ld; 2 2 seen %ld times, 0 2 %ld, first stage %ld, even before 0 %ld, halts %ld\n",
         what, words, ntrips, longest, n22, n02, nstage1, neven0, halts);
}

int main(int ac, char **av) {
  std::string m = ac > 1 ? av[1] : ""; long t, words = 0, halts = 0, longest = 0;
  if (m == "word" && ac == 4) {
    V v{(unsigned char)atoi(av[2])}; for (char *s = av[3]; *s; s++) v.push_back(*s - '0');
    bool h = run(v, true, t); printf(h ? "HALTS in trip %ld\n" : "used up in trip %ld\n", t); return 0;
  }
  if (m == "pairs" && ac == 5) {
    int L = atoi(av[2]);
    for (long id = atol(av[3]); id < 5L << L; id += atol(av[4])) {
      V v{(unsigned char)(1 + (id >> L))}; for (int i = 0; i < L; i++) { v.push_back(1); v.push_back(3 + (id >> i & 1)); }
      halts += run(v, false, t); words++; longest = std::max(longest, t);
    }
    report(("pairs " + std::string(av[2])).c_str(), words, halts, longest); return 0;
  }
  if (m == "random" && ac == 7) {
    std::string k = av[2]; int lo = atoi(av[3]), hi = atoi(av[4]); std::mt19937 g(atoi(av[5])); time_t t0 = time(0);
    while (time(0) - t0 < atoi(av[6])) {
      V v{(unsigned char)(1 + g() % 5)}; int L = lo + g() % (hi - lo + 1), bias = 5 + g() % 91;
      for (int i = 0; i < L; i++) {
        if (k == "pairs") { v.push_back(1); v.push_back((int)(g() % 100) < bias ? 3 : 4); continue; }
        int r = g() % 3; if (k == "wall" && r == 2 && (i == 0 || v.back() != 1)) r = g() % 2;
        v.push_back("134"[r] - '0');
      }
      V start = v; bool h = run(v, false, t); words++; longest = std::max(longest, t);
      if (h) { halts++; printf("halts in trip %ld: %d ", t, start[0]); for (size_t i = 1; i < start.size(); i++) putchar('0' + start[i]); puts(""); }
    }
    report(k.c_str(), words, halts, longest); return 0;
  }
  if (m == "real" && ac == 3) {
    V v{2, 1, 3}, o; long ee = 0, last = 0; time_t t0 = time(0);
    for (t = 1; (t & 255) || time(0) - t0 < atoi(av[2]); t++) {
      if (trip(v, o, true) == HALTS) { printf("HALTS in trip %ld\n", t); return 0; }
      for (size_t i = 0; i + 1 < v.size(); i++) if (v[i] % 2 == 0 && v[i + 1] % 2 == 0) {
        ee++; last = t; if (v[i] == 2 && v[i + 1] == 2) n22++; if (v[i] == 0 && v[i + 1] == 2) n02++;
      }
    }
    printf("blank-tape run, %ld trips: two even neighbours %ld times (last in trip %ld), 2 2 %ld times, 0 2 %ld times\n", ntrips, ee, last, n22, n02);
    return 0;
  }
  puts("see the top of stages.cpp for the ways to run this"); return 1;
}
