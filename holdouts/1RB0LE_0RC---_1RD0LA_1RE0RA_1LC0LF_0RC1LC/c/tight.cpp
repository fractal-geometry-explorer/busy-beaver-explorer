// How close together must irregular blocks be to make 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC halt, and how
// close do they get?  A wall is a list of blocks of 1s with single 0s between them, then the final 11, with E on
// the blank after it; a block is irregular when its length is not 1 mod 4.  The SPAN of a wall is the smallest
// distance, in blocks, from an irregular block to the second next one (99: fewer than three irregular blocks).
// The PATTERN is an irregular block of at least 6, then 2 1 2 1; nearly all halting walls contain it.
//   g++ -O2 -o tight tight.cpp
//   ./tight random SEED SECONDS          random walls, one bounce: halts and new patterns, by span
//   ./tight all MAXLEN N SHARD SHARDS    every wall of N blocks of length 1..MAXLEN with span at least 3
//   ./tight squeeze SEED SECONDS         hill climb over walls with one marker: make the span as small as possible
//                                        at a later bounce (up to 900 bounces per wall)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
extern "C" {
#include "bounce.c"
}
using namespace std;
typedef vector<int> Wall;

bool irregular(int block) { return block % 4 != 1; }
int span(const Wall &w) {
  int a = -1, b = -1, best = 99;
  for (int i = 0; i < (int)w.size(); i++)
    if (irregular(w[i])) { if (a >= 0) best = min(best, i - a); a = b; b = i; }
  return best;
}
bool pattern(const Wall &w) {
  for (size_t i = 0; i + 4 < w.size(); i++)
    if (w[i] >= 6 && irregular(w[i]) && w[i + 1] == 2 && w[i + 2] == 1 && w[i + 3] == 2 && w[i + 4] == 1) return true;
  return false;
}
string show(const Wall &w, size_t most = 1000) {
  string s;
  for (size_t i = 0; i < min(most, w.size()); i++) s += to_string(w[i]) + " ";
  return s;
}
// one bounce of the machine; true when it halts
bool halts(Wall &w) {
  static vector<uint8_t> t;
  size_t n = 0;
  for (int b : w) n += b + 1;
  long pad = n + 400, p = pad, out[3];
  t.assign(pad + n + 16, 0);
  for (int b : w) { fill(t.begin() + p, t.begin() + p + b, 1); p += b + 1; }
  t[p] = t[p + 1] = 1;
  int r = bounce(t.data(), t.size(), p + 2, 1L << 40, out);
  if (r == 1) return true;
  if (r) { printf("the head left the buffer: %s\n", show(w).c_str()); exit(2); }
  w.clear();
  long i = 0, e = out[2];
  while (!t[i]) i++;
  while (!t[e - 1]) e--;
  while (i < e) { long j = i; while (j < e && t[j]) j++; w.push_back(j - i); i = j + 1; }
  w.pop_back();
  return false;
}
struct Count { long walls = 0, halt = 0, made = 0; };
void one(const Wall &w, map<int, Count> &count) {
  int s = span(w);
  Count &c = count[s < 10 || s == 99 ? s : 10];
  c.walls++;
  Wall after = w;
  if (halts(after)) { c.halt++; if (s > 3) printf("LOOSE HALT %s\n", show(w).c_str()); }
  else if (!pattern(w) && pattern(after)) c.made++;
}
void report(map<int, Count> &count) {
  printf("%8s %10s %8s %18s\n", "span", "walls", "halt", "pattern appears");
  for (auto &c : count)
    printf("%8s %10ld %8ld %18ld\n", c.first == 99 ? "none" : c.first == 10 ? ">=10" : to_string(c.first).c_str(), c.second.walls, c.second.halt, c.second.made);
}

mt19937 rng;
int pick(int a, int b) { return a + (int)(rng() % (b - a + 1)); }
bool time_left(double seconds) { return (double)clock() / CLOCKS_PER_SEC < seconds; }

void random_walls(double seconds) {
  const int odd[] = {3, 4, 7, 8, 10, 14};
  map<int, Count> count;
  while (time_left(seconds)) {
    Wall w;
    int n = pick(6, 26), density = pick(1, 9);
    for (int i = 0; i < n; i++)
      if (pick(0, 19) < density) w.push_back(pick(0, 2) ? pick(0, 1) ? 2 : 6 : odd[pick(0, 5)]);
      else w.push_back(pick(0, 2) ? 1 : 5 + 4 * (pick(0, 3) == 0));
    one(w, count);
  }
  report(count);
}
void all_walls(int maxlen, int n, int shard, int shards) {
  long total = 1;
  for (int i = 0; i < n; i++) total *= maxlen;
  map<int, Count> count;
  for (long k = shard; k < total; k += shards) {
    Wall w;
    long q = k;
    for (int i = 0; i < n; i++) { w.push_back(1 + q % maxlen); q /= maxlen; }
    if (span(w) > 2) one(w, count);
  }
  report(count);
}
// one marker, at least 3 blocks from either end
bool one_marker(const Wall &w) {
  int k = 0;
  for (size_t i = 0; i < w.size(); i++)
    if (irregular(w[i])) { k++; if (i < 3 || i + 3 > w.size()) return false; }
  return k == 1 && w.size() <= 70;
}
long walls = 0, bounces = 0, halted = 0;
int tightest(Wall w, string &where) {
  int best = 99;
  Wall start = w;
  walls++;
  for (int n = 0; n < 900 && w.size() <= 500; n++) {
    bounces++;
    if (halts(w)) { halted++; printf("HALT from %s\n", show(start).c_str()); return 0; }
    if (n >= 15 && span(w) < best) { best = span(w); where = "after bounce " + to_string(n + 1) + ": " + show(w, 26); }
  }
  return best;
}
void squeeze(double seconds) {
  map<int, long> ends;
  int record = 100;
  string from, where;
  while (time_left(seconds)) {
    Wall w;
    do {
      w.clear();
      for (int n = pick(12, 32); n--;) { w.push_back(1); w.push_back(4 * (pick(0, 3) ? 1 : pick(1, 3)) + 1); }
      w[pick(3, w.size() - 4)] = 4 * pick(0, 2) + 2;
    } while (!one_marker(w));
    string at;
    int best = tightest(w, at);
    for (int stale = 0; stale < 60 && time_left(seconds);) {
      Wall t = w;
      for (int changes = pick(1, 3); changes--;) {
        int i = pick(0, t.size() - 1), kind = pick(0, 3);
        if (kind == 0) t[i] = irregular(t[i]) ? 4 * pick(0, 3) + 2 : 4 * pick(0, 3) + 1;
        else if (kind == 1) t.erase(t.begin() + i);
        else if (kind == 2) t.insert(t.begin() + i, pick(0, 1) ? 1 : 5);
        else if (i + 1 < (int)t.size()) swap(t[i], t[i + 1]);
      }
      if (!one_marker(t)) { stale++; continue; }
      string at2;
      int s = tightest(t, at2);
      stale = s < best ? 0 : stale + 1;
      if (s <= best) { best = s; w = t; at = at2; }
    }
    ends[best]++;
    if (best < record) { record = best; from = show(w); where = at; }
  }
  printf("%ld walls with one marker, %ld bounces, %ld halts; smallest span after each climb:", walls, bounces, halted);
  for (auto &e : ends) printf(" %d(x%ld)", e.first, e.second);
  printf("\nsmallest %d, from %s\n  %s\n", record, from.c_str(), where.c_str());
}
int main(int argc, char **argv) {
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "random" && argc == 4) { rng.seed(atoi(argv[2])); random_walls(atof(argv[3])); }
  else if (mode == "all" && argc == 6) all_walls(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]));
  else if (mode == "squeeze" && argc == 4) { rng.seed(atoi(argv[2])); squeeze(atof(argv[3])); }
  else { puts("see the top of tight.cpp"); return 1; }
}
