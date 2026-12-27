// The tape at the left end as a word over the letters a = 100, B = 1010, c = 1110.
// usage: letters STEPS [EVERY]         the run from blank tape: at every long-round visit to a new left cell parse the whole tape
//        letters random SEED ROUNDS    the same from a random word of letters on a blank tape (rounds that do not halt)
// Prints the visits checked, those whose tape is not such a word, the remainders at the right end, and at every EVERY-th visit the walls
// (runs of a of odd length): their number and the distances of the first ones from the left end.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
static const char *TM[6][2] = {{"1RB", "0LB"}, {"1RC", "1LE"}, {"1LD", "0RF"}, {"", "1LB"}, {"0LA", "0LC"}, {"1LB", "1RA"}};
int main(int argc, char **argv) {
  if (argc < 2) return 1;
  bool rnd = !strcmp(argv[1], "random");
  double limit = rnd ? 1e18 : atof(argv[1]);
  long rounds = rnd ? atol(argv[3]) : 1L << 60, every = rnd ? rounds / 10 : argc > 2 ? atol(argv[2]) : 1000;
  int wr[12], mv[12], to[12];
  for (int i = 0; i < 12; i++) {
    const char *e = TM[i / 2][i % 2];
    wr[i] = *e ? e[0] - '0' : 0, mv[i] = *e && e[1] == 'R' ? 1 : -1, to[i] = *e ? e[2] - 'A' : -1;
  }
  const long SIZE = 1 << 21;
  vector<unsigned char> t(SIZE, 0);
  long p = SIZE / 2, lo = p, hi = p;
  int q = 0;
  if (rnd) {
    mt19937_64 g(atoll(argv[2]));
    string x;
    int share = 2 + g() % 5;
    while (x.size() < 3000) x += (int)(g() % 8) < share ? "100" : g() & 1 ? "1010" : "1110";
    for (size_t i = 0; i < x.size(); i++) t[p + i] = x[i] - '0';
    hi = p + x.size(), lo = --p, q = 4;
  }
  long visits = 0, bad = 0;
  map<string, long> tails;
  for (double n = 0; n < limit && visits < rounds; n++) {
    int i = 2 * q + t[p];
    if (to[i] < 0) { printf("halt after %ld visits\n", visits); break; }
    t[p] = wr[i], p += mv[i], q = to[i];
    if (p > hi) hi = p;
    if (p >= lo) continue;
    lo = p;
    if (q != 4) continue;   // the other visits (state A or B) are a few steps later
    visits++;
    long e = hi;
    while (e > lo && !t[e]) e--;
    long x = lo;
    while (x < e && !t[x]) x++;
    int run = 0, walls = 0;
    string at;
    auto close = [&]() { if (run & 1) { if (++walls <= 8) at += " " + to_string(x - 3 * run - lo); } run = 0; };
    while (x <= e) {   // t[x] = 1
      if (!t[x + 1] && !t[x + 2] && t[x + 3]) x += 3, run++;
      else if (!t[x + 1] && t[x + 2] && !t[x + 3] && x + 3 < e) { close(); x += 4; }
      else if (t[x + 1] && t[x + 2] && !t[x + 3] && t[x + 4]) { close(); x += 4; }
      else break;
    }
    close();
    string tail;
    for (long y = x; y <= e && y < x + 12; y++) tail += '0' + t[y];
    if (e - x > 8) { if (bad++ < 5) printf("visit %ld: no word from cell %ld of %ld on: %s\n", visits, x - lo, e - lo, tail.c_str()); }
    else tails[tail]++;
    if (visits % every == 0) printf("visit %ld, step %.4g, %ld cells, %d walls:%s\n", visits, n + 1, e - lo, walls, at.c_str());
  }
  printf("%ld visits, %ld not a word of letters; right-end remainders:", visits, bad);
  for (auto &y : tails) printf(" %s:%ld", y.first.c_str(), y.second);
  puts("");
}
