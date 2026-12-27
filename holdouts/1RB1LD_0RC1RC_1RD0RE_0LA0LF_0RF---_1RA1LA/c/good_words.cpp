// Tests a property of the tape of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA at the moments when the head arrives at
// the blank right end.
//
// Write the tape from its first 1 as runs of ones separated by single 0s (00 is a run of length 0). The word is GOOD if
//   - the first run and every run right after an empty run has a length divisible by 3, and is not empty;
//   - every other run has length 0 or 2 mod 3;
//   - the last run is not empty, and the word ends with the 0 after it.
// An arrival is good if the tape is  w 01 A>,  w 11 C>  or  w 111 C>  with w good.
// A trip goes from one arrival to the next.
//
//   ./good_words all N               every good w up to N cells, all three forms, one trip each
//   ./good_words random SEED W TRIPS W random good w, as  w 01 A>,  up to TRIPS trips each
//
// Prints how many trips end good, not good, or in a halt, the first arrival that is not good, and the shortest tapes that halt.
// g++ -O2 -std=c++17 -o good_words good_words.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;

static const char *TABLE = "1RB1LD0RC1RC1RD0RE0LA0LF0RF---1RA1LA";
static const int SIZE = 1 << 16, START = 4096;
static unsigned char tape[SIZE];
typedef vector<int> Runs;

static bool good(const Runs &r) {
  if (r.empty() || r.back() == 0) return false;
  for (size_t i = 0; i < r.size(); i++) {
    bool fresh = i == 0 || r[i - 1] == 0;
    if (fresh ? (r[i] == 0 || r[i] % 3) : r[i] % 3 == 1) return false;
  }
  return true;
}
static int cells(const Runs &r) { int n = 0; for (int x : r) n += x + 1; return n; }

enum Result { GOOD, NOT_GOOD, HALT, OUT_OF_ROOM };
struct Run { long pos, right, steps; int state; };

static Run load(const Runs &w, const char *tail, int state) {
  memset(tape, 0, SIZE);
  long p = START;
  for (int x : w) { for (int i = 0; i < x; i++) tape[p++] = 1; p++; }
  for (const char *c = tail; *c; c++) tape[p++] = *c - '0';
  return {p, p - 1, 0, state};
}
static bool arrival_good(const Run &m) {
  Runs r; int n = 0; long i = 0;
  while (!tape[i]) i++;
  for (; i < m.pos; i++) if (tape[i]) n++; else { r.push_back(n); n = 0; }
  // r = closed runs, n = ones next to the head
  if (m.state == 0) { if (n != 1 || r.empty() || r.back() != 0) return false; r.pop_back(); return good(r); }
  return (n == 2 || n == 3) && good(r);
}
static Result trip(Run &m) {
  bool left = false;
  for (;;) {
    const char *e = TABLE + m.state * 6 + tape[m.pos] * 3;
    if (*e == '-') return HALT;
    tape[m.pos] = *e - '0';
    if (tape[m.pos]) m.right = max(m.right, m.pos);
    while (!tape[m.right]) m.right--;
    bool r = e[1] == 'R';
    m.pos += r ? 1 : -1;
    m.state = e[2] - 'A';
    m.steps++;
    if (m.pos < m.right) left = true;
    if (m.pos < 8 || m.pos > SIZE - 8) return OUT_OF_ROOM;
    if (left && r && m.pos > m.right && (m.state == 0 || m.state == 2)) return arrival_good(m) ? GOOD : NOT_GOOD;
  }
}

static long words, count_[4], halted;
static set<pair<int, pair<Runs, long>>> shortest;
static bool noted = false;
static void follow(const Runs &w, const char *tail, int state, int trips) {
  words++;
  Run m = load(w, tail, state);
  for (int i = 0; i < trips; i++) {
    Result x = trip(m);
    count_[x]++;
    if (x == NOT_GOOD && !noted) { // show the first arrival that is not good
      noted = true;
      printf("not good after %ld steps from", m.steps); for (int r : w) printf(" %d", r);
      printf(" + %s: ", tail); long a = 0; while (!tape[a]) a++;
      for (; a < m.pos; a++) putchar('0' + tape[a]);
      printf(" %c>\n", 'A' + m.state);
    }
    if (x == HALT) {
      halted++;
      shortest.insert({cells(w), {w, m.steps}});
      if (shortest.size() > 8) shortest.erase(prev(shortest.end()));
    }
    if (x == HALT || x == OUT_OF_ROOM) return;
  }
}
static void all(Runs &w, int room) {
  if (good(w)) { follow(w, "01", 0, 1); follow(w, "11", 2, 1); follow(w, "111", 2, 1); }
  bool fresh = w.empty() || w.back() == 0;
  for (int n = 0; n + 1 <= room; n++) {
    if (fresh ? (n == 0 || n % 3) : n % 3 == 1) continue;
    w.push_back(n); all(w, room - n - 1); w.pop_back();
  }
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "all")) { Runs w; all(w, atoi(argv[2])); }
  else if (argc == 5 && !strcmp(argv[1], "random")) {
    mt19937_64 g(atol(argv[2]));
    const int lengths[] = {2, 2, 2, 3, 5, 6, 8, 9, 11, 14};
    for (long k = atol(argv[3]); k > 0;) {
      Runs w; int n = 2 + g() % 22;
      for (int i = 0; i < n; i++) {
        if (i == 0 || w.back() == 0) w.push_back(3 * (1 + g() % 4));
        else if (g() % 6 == 0) w.push_back(0);
        else w.push_back(lengths[g() % 10]);
      }
      if (!good(w)) continue;
      k--; follow(w, "01", 0, atoi(argv[4]));
    }
  } else { fprintf(stderr, "usage: good_words all N | random SEED WORDS TRIPS\n"); return 2; }
  printf("tapes %ld, trips ending good %ld, not good %ld, halting tapes %ld, out of room %ld\n", words, count_[GOOD], count_[NOT_GOOD], halted, count_[OUT_OF_ROOM]);
  for (auto &h : shortest) { printf("halts after %ld steps, %d cells, runs", h.second.second, h.first); for (int x : h.second.first) printf(" %d", x); puts(""); }
}
