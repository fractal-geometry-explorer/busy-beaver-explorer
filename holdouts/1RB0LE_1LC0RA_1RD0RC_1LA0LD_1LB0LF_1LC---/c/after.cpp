// What is written after 10000? (START 0: this machine, 4: the mirror partner)
//   g++ -O2 -o after c/after.cpp
//   ./after far START STEPS             real run; at every visit (state C at the left end, header 11100100) look behind each 10000
//   ./after test HOW TAPES SEED [CELLS] change real tapes and run each for 3 * 10^5 steps; count what single trips of the head write
//     HOW = same    unchanged tape
//           right   right end cut at a random place
//           left    left end replaced by the header and u u u, attached at a random place of the text
//           letter  the same, attached right behind a letter u
//           join    as letter, then 6 joins to other places of real tapes where the last CELLS cells agree
// Real text: 10000 is followed by 01000101 or 10110001. The word 1000010101000 is in most tapes that halt.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Rule { int write, move, next; };
static Rule rule[12];  // index 2 * state + cell
static const unsigned char HEADER[8] = {1, 1, 1, 0, 0, 1, 0, 0};
static const long Z = 1 << 23;
static unsigned char t[2 * Z], flag[2 * Z];
static const string GOOD1 = "1000001000101", GOOD2 = "1000010110001", WORD = "1000010101000";

static bool is10000(long q) { return t[q] && !t[q + 1] && !t[q + 2] && !t[q + 3] && !t[q + 4]; }
static string cells(long a, long b) { string s; for (; a < b; a++) s += char('0' + t[a]); return s; }
static bool visit(long p, int s) { return s == 4 && !memcmp(t + p, HEADER, 8); }

static void farRun(int start, long steps) {
  long p = Z, lo = p, hi = p, visits = 0, report = 1000000000;
  int s = 2 * start;
  map<string, long> seen;
  for (long i = 1; i <= steps; i++) {
    const Rule &r = rule[s | t[p]];
    if (r.write < 0) { printf("HALT after %ld steps\n", i - 1); return; }
    t[p] = r.write; p += r.move; s = r.next;
    if (p > hi) hi = p;
    if (p <= lo) {
      lo = p;
      if (visit(p, s)) {
        visits++;
        const unsigned char *q = t + lo, *end = t + hi - 13;
        while (q < end && (q = (const unsigned char *)memmem(q, end - q + 4, "\1\0\0\0\0", 5))) {
          string x = cells(q - t, q - t + 13);
          if (!seen[x]++) printf("new: %s at step %ld\n", x.c_str(), i);
          q++;
        }
      }
    }
    if (i == report || i == steps) {
      printf("steps %ld visits %ld cells %ld:", i, visits, hi - lo + 1);
      for (auto &m : seen) printf(" %s %ld", m.first.c_str(), m.second);
      puts(""); fflush(stdout); report *= 2;
    }
  }
}

// tapes of the real run at visits from step `from` on
static void sample(int start, long from, int count, vector<string> &out) {
  memset(t, 0, sizeof t);
  long p = Z, lo = p, hi = p, turn = 0;
  int s = 2 * start;
  for (long i = 1; count; i++) {
    const Rule &r = rule[s | t[p]];
    t[p] = r.write; p += r.move; s = r.next;
    hi = max(hi, p); turn = max(turn, p - lo); lo = min(lo, p);
    if (p > lo || turn <= 40) continue;
    turn = 0;
    if (i >= from && visit(p, s)) { out.push_back(cells(lo, hi + 1)); count--; }
  }
  memset(t, 0, sizeof t);
}

// count the texts behind each 10000 that a trip of the head leaves (seen when the head is back 8 cells further left)
static bool testRun(const string &w, long steps, map<string, long> &seen) {
  static long oldLo = 0, oldHi = 2 * Z - 1;
  memset(t + oldLo, 0, oldHi - oldLo + 1); memset(flag + oldLo, 0, oldHi - oldLo + 1);
  for (size_t i = 0; i < w.size(); i++) t[Z + i] = w[i] - '0';
  long p = Z, lo = p, hi = p + w.size();
  int s = 4;
  bool halt = false;
  for (long i = 0; i < steps; i++) {
    const Rule &r = rule[s | t[p]];
    if (r.write < 0) { halt = true; break; }
    if (t[p] != r.write) {
      t[p] = r.write;
      if (r.write) { if (is10000(p)) flag[p] = 1; }
      else for (int d = 1; d <= 4; d++) if (is10000(p - d)) flag[p - d] = 1;
    }
    p += r.move; s = r.next;
    lo = min(lo, p); hi = max(hi, p);
    if (flag[p + 8]) { flag[p + 8] = 0; if (p > lo && is10000(p + 8) && p + 24 < hi) seen[cells(p + 8, p + 21)]++; }
  }
  oldLo = lo - 20; oldHi = hi + 20;
  return halt;
}

int main(int argc, char **argv) {
  const char *T[6] = {"1RB0LE", "1LC0RA", "1RD0RC", "1LA0LD", "1LB0LF", "1LC---"};
  for (int i = 0; i < 12; i++) {
    const char *r = T[i / 2] + 3 * (i & 1);
    if (r[0] == '-') rule[i] = {-1, 0, 0};
    else rule[i] = {r[0] - '0', r[1] == 'R' ? 1 : -1, 2 * (r[2] - 'A')};
  }
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "far" && argc > 3) { farRun(atoi(argv[2]), atof(argv[3])); return 0; }
  if (mode != "test" || argc < 5) { puts("see the head of this file"); return 1; }
  string how = argv[2]; int tapes = atoi(argv[3]), agree = argc > 5 ? atoi(argv[5]) : 24;
  mt19937_64 rnd(atoi(argv[4]));
  auto below = [&](long n) { return long(rnd() % n); };
  vector<string> real;
  sample(0, 10000000, 400, real); sample(4, 10000000, 400, real); sample(0, 72000000, 400, real);
  const string U = "101100", H = "11100100";
  map<string, long> seen;
  long other = 0, word = 0, halts = 0;
  for (int n = 0; n < tapes;) {
    string w = real[below(real.size())], x;
    if (how == "same") x = w;
    if (how == "right") x = w.substr(0, 1200 + below(w.size() - 1200));
    if (how == "left") x = H + U + U + U + w.substr(8 + below(w.size() - 608));
    if (how == "letter" || how == "join") {
      long p;
      do p = 8 + below(w.size() - 608); while (w.compare(p, 6, U));
      p += 6; x = H + U + U + U;
      bool ok = true;
      for (int k = 0; how == "join" && k < 6 && ok; k++) {
        x += w.substr(p, 40 + below(61));
        string key = x.substr(x.size() - agree);
        vector<long> at;
        for (int tries = 0; tries < 300 && at.empty(); tries++) {
          w = real[below(real.size())];
          for (size_t q = w.find(key, 8); q != string::npos && q + 600 < w.size(); q = w.find(key, q + 1)) at.push_back(q);
        }
        ok = !at.empty();
        if (ok) p = at[below(at.size())] + agree;
      }
      if (!ok) continue;
      x += w.substr(p);
    }
    if (x.empty()) { puts("unknown HOW"); return 1; }
    n++;
    map<string, long> now;
    if (testRun(x, 300000, now)) { if (!halts++) printf("halts: %s\n", x.c_str()); }
    bool bad = false;
    for (auto &m : now) { seen[m.first] += m.second; bad |= m.first != GOOD1 && m.first != GOOD2; }
    other += bad; word += now.count(WORD);
  }
  printf("%s: tapes %d, with another text behind 10000: %ld, with the word: %ld, halting: %ld\n", argc > 5 ? (how + " " + argv[5]).c_str() : how.c_str(), tapes, other, word, halts);
  for (auto &m : seen) printf("  %s %ld\n", m.first.c_str(), m.second);
}
