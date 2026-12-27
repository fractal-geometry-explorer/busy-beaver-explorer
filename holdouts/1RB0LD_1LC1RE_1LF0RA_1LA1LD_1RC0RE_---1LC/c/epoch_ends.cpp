// What does the right end look like after an epoch, if everything left of the last six cells is random?
// usage: ./epoch_ends WORD PARTICLES DEPTH SEED      (g++ -O3 -o epoch_ends epoch_ends.cpp)
// An epoch starts with C on the first blank cell behind the six-cell WORD and ends when C reads a 0 on the next
// fresh blank cell.  Cells left of WORD are drawn at random when the head first reaches them.  PARTICLES copies run
// side by side; after each new cell the ended ones are replaced by copies of running ones, so that long epochs are
// sampled too.  Prints, by the number of cells drawn, how epochs of that length end (last six cells, or HALT).
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
static const char *TM = "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC";
static int wr[12], mv[12], nx[12];
struct Tape { std::vector<char> t; int s; };  // t is stored from right to left: t.back() is the leftmost known cell
// Runs until the head leaves on the left (0), C reads a 0 on fresh blank tape on the right (1), or the machine halts (2).
static int run(Tape &a, int i, bool first) {  // i = index of the head in t, -1 = first blank cell on the right
  for (;;) {
    if (i == (int)a.t.size()) return 0;
    if (i < 0) {
      if (a.s == 2 && !first) return 1;
      a.t.insert(a.t.begin(), 0); i = 0;
    }
    first = false;
    int k = 2 * a.s + a.t[i];
    if (wr[k] < 0) return 2;
    a.t[i] = wr[k]; i -= mv[k]; a.s = nx[k];
  }
}
int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: epoch_ends WORD PARTICLES DEPTH SEED\n"); return 1; }
  for (int i = 0; i < 12; i++) {
    const char *q = TM + i / 2 * 7 + i % 2 * 3;
    wr[i] = *q == '-' ? -1 : *q - '0'; mv[i] = q[1] == 'R' ? 1 : -1; nx[i] = q[2] - 'A';
  }
  std::string w = argv[1]; int n = atoi(argv[2]), depth = atoi(argv[3]); std::mt19937_64 rng(atoi(argv[4]));
  Tape a; a.s = 2; for (int i = (int)w.size() - 1; i >= 0; i--) a.t.push_back(w[i] - '0');
  if (run(a, -1, true) != 0) { printf("%s: the epoch ends inside the word\n", w.c_str()); return 0; }
  std::vector<Tape> cur(n, a); std::map<std::string, long> ends;
  for (int d = 1; d <= depth; d++) {
    std::vector<Tape> alive; alive.reserve(n);
    for (Tape &b : cur) {
      b.t.push_back(rng() >> 17 & 1);
      int r = run(b, (int)b.t.size() - 1, false);
      if (r == 0) { alive.push_back(std::move(b)); continue; }
      std::string e = "HALT";
      if (r == 1) { e = ""; for (int i = 5; i >= 0; i--) e += char('0' + b.t[i]); }
      ends[e]++;
    }
    if (d % 10 == 0) {
      printf("%s cells %d-%d:", w.c_str(), d - 9, d);
      for (auto &e : ends) printf(" %s %ld", e.first.c_str(), e.second);
      puts(""); fflush(stdout); ends.clear();
    }
    if (alive.empty()) break;
    size_t m = alive.size();
    while ((int)alive.size() < n) alive.push_back(alive[rng() % m]);
    cur.swap(alive);
  }
}
