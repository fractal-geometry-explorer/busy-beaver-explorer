// How much of the tape is made of the two words 01010 and 11111110 when the head reaches a new leftmost cell, and
// how much is made of 110 and 10 when it reaches a new rightmost cell.
// ./words STEPS START   (START 0, 2, 3: the runs of Z, X, Y as one table; states are Z's)
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;

static const char *TABLE[6] = {"1RB0LD", "0RC1RA", "1RD1RB", "1RE1LE", "1LF0LA", "---1LA"};

// Greedy reading of `tape` from its left (or right) end; what fits neither word is collected in `other`.
struct Reading { long first = 0, second = 0, left_over = 0; map<string, long> other; };
static Reading read_words(const string &tape, const string &a, const string &b) {
  Reading r;
  string cur;
  for (size_t k = 0; k <= tape.size();) {
    bool is_b = !tape.compare(k, b.size(), b), is_a = !is_b && !tape.compare(k, a.size(), a);
    if ((is_a || is_b || k == tape.size()) && !cur.empty()) { r.other[cur]++; r.left_over += cur.size(); cur.clear(); }
    if (k == tape.size()) break;
    if (is_b) { r.second++; k += b.size(); }
    else if (is_a) { r.first++; k += a.size(); }
    else cur += tape[k++];
  }
  return r;
}

static void report(const char *side, long step, size_t width, const Reading &r) {
  printf("%-9s step %-11ld cells %-7zu first word %-6ld second word %-6ld other cells %ld (%.1f%%), most often:", side, step, width,
         r.first, r.second, r.left_over, 100.0 * r.left_over / width);
  multimap<long, string> by;
  for (auto &p : r.other) by.insert({p.second, p.first});
  int n = 0;
  for (auto i = by.rbegin(); i != by.rend() && n < 3; ++i, ++n) printf(" %s x%ld", i->second.c_str(), i->first);
  puts("");
}

int main(int argc, char **argv) {
  if (argc != 3) return fprintf(stderr, "usage: words STEPS START\n"), 2;
  const long steps = (long)atof(argv[1]), origin = 1L << 23;
  int write[6][2], move[6][2], next[6][2], s = atoi(argv[2]);
  for (int q = 0; q < 6; q++)
    for (int c = 0; c < 2; c++) {
      const char *t = TABLE[q] + 3 * c;
      write[q][c] = t[0] == '1'; move[q][c] = t[1] == 'R' ? 1 : -1; next[q][c] = t[0] == '-' ? -1 : t[2] - 'A';
    }
  vector<unsigned char> tape(2 * origin);
  long h = origin, lo = h, hi = h, next_lo = 1000000, next_hi = 1000000;
  auto cells = [&](long from, long to) { string w; for (long k = from; k <= to; k++) w += char('0' + tape[k]); return w; };
  for (long i = 0; i < steps; i++) {
    int c = tape[h], q = s;
    if (next[q][c] < 0) return printf("halt at step %ld\n", i), 0;
    tape[h] = write[q][c]; h += move[q][c]; s = next[q][c];
    if (h < lo) {
      lo = h;
      if (i >= next_lo) { next_lo *= 8; report("leftmost", i, hi - lo, read_words(cells(lo + 1, hi), "01010", "11111110")); }
    } else if (h > hi) {
      hi = h;
      if (hi + 2 >= 2 * origin) return puts("tape full"), 1;
      if (i >= next_hi) { // read from the right end, where the pass has just ended
        next_hi *= 8;
        string w = cells(lo, hi - 1), rev(w.rbegin(), w.rend());
        report("rightmost", i, w.size(), read_words(rev, "01", "011"));
      }
    }
  }
}
