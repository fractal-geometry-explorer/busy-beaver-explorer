// The same question as epoch_ends.cpp, for every left part instead of random ones.
// usage: ./all_lefts WORD CELLS      (g++ -O3 -o all_lefts all_lefts.cpp; 25 cells: about 10 s and 1 GB)
// Follows the epoch that starts with C on the first blank cell behind the six-cell WORD, for all values of the first
// CELLS cells left of WORD that the head reaches (equal situations are followed once).  Prints how the epochs end.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
typedef unsigned long long U;
static const char *TM = "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC";
static int wr[12], mv[12], nx[12];
// n known cells, bit 0 the leftmost; s = state in which the head leaves them on the left, or END, or HALT
enum { END = 6, HALT = 7 };
struct Part {
  U r; int n, s;
  bool operator==(const Part &o) const { return r == o.r && n == o.n && s == o.s; }
};
struct Hash { size_t operator()(const Part &k) const { return (k.r * 0x9E3779B97F4A7C15ULL) ^ (k.r >> 29) ^ (U)k.n * 0x7F4A7C15F39CC060ULL ^ (U)k.s * 0x1234567ULL; } };
static std::unordered_map<Part, Part, Hash> memo;
static Part enter(U r, int n, int s);
// the head stands in state s on a cell c, to the left of the part (r, n)
static Part cell(int c, U r, int n, int s) {
  for (;;) {
    int q = 2 * s + c;
    if (wr[q] < 0) return {0, 0, HALT};
    c = wr[q]; s = nx[q];
    if (mv[q] < 0) return {r << 1 | (U)c, n + 1, s};
    Part x = enter(r, n, s);
    if (x.s == HALT) return x;
    if (x.s == END) return {x.r << 1 | (U)c, x.n + 1, END};
    r = x.r; n = x.n; s = x.s;
  }
}
// the head enters the part from the left in state s; behind the part the tape is blank
static Part enter(U r, int n, int s) {
  Part k{r, n, s};
  auto it = memo.find(k);
  if (it != memo.end()) return it->second;
  if (n >= 62) { fprintf(stderr, "too many cells\n"); exit(1); }
  Part o = n ? cell(r & 1, r >> 1, n - 1, s) : s == 2 ? Part{0, 0, END} : cell(0, 0, 0, s);
  memo[k] = o;
  return o;
}
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: all_lefts WORD CELLS\n"); return 1; }
  for (int i = 0; i < 12; i++) {
    const char *q = TM + i / 2 * 7 + i % 2 * 3;
    wr[i] = *q == '-' ? -1 : *q - '0'; mv[i] = q[1] == 'R' ? 1 : -1; nx[i] = q[2] - 'A';
  }
  std::string w = argv[1]; int cells = atoi(argv[2]);
  // C on the blank cell behind the word: it writes a 1 and moves left; from there cell by cell to the left
  Part a{1, 1, nx[4]};
  for (int i = (int)w.size() - 1; i >= 0 && a.s < END; i--) a = cell(w[i] - '0', a.r, a.n, a.s);
  if (a.s >= END) { printf("%s: %s inside the word\n", w.c_str(), a.s == END ? "the epoch ends" : "halts"); return 0; }
  std::vector<Part> cur{a}; std::unordered_set<Part, Hash> seen{a}; std::map<std::string, long> ends; long tests = 0;
  for (int d = 1; d <= cells; d++) {
    std::vector<Part> next;
    for (const Part &p : cur) for (int c = 0; c < 2; c++) {
      Part y = cell(c, p.r, p.n, p.s); tests++;
      if (y.s < END) { if (seen.insert(y).second) next.push_back(y); continue; }
      std::string e = "HALT";
      if (y.s == END) { e = ""; for (int i = 6; i >= 1; i--) e += char('0' + (y.r >> (y.n - i) & 1)); }
      ends[e]++;
    }
    cur.swap(next);
  }
  printf("%s, all left parts up to %d cells: %ld tests, %zu epochs still running; ends:", w.c_str(), cells, tests, cur.size());
  for (auto &e : ends) printf(" %s %ld", e.first.c_str(), e.second);
  puts("");
}
