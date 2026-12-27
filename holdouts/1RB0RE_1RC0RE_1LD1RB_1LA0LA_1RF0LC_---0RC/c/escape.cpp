// Guided search for a tape in front of the right end of 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC that takes the end out of its usual 13 words,
// or makes the machine halt there.  Used for the left tapes in py/right_end.py, which checks them independently.
//
// The last N cells of the real right end stand in front of blank tape.  Cells to the left are chosen at random when the head first reads
// them (single cells, or whole numbers (110)^k 1010).  When the head is 60 cells from the end after a visit, the last 14 cells are read
// and the configuration is kept.  A configuration is worth more if a longer suffix of its tape, behind fresh random cells, leaves the
// list in one of 24 short runs; valuable configurations are continued more often.
//
// usage: g++ -O2 -o escape escape.cpp && ./escape N SECONDS SEED      (N at most 40)
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
static const int W[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 0}, {1, 0}, {9, 0}};
static const int D[6][2] = {{1, 1}, {1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {1, 1}};
static const int Q[6][2] = {{1, 4}, {2, 4}, {3, 1}, {0, 0}, {5, 2}, {9, 2}};
static const string END = "1011011011011010101101101010110110101101";
static const set<string> LIST = {
    "01010101101101", "01011011010101", "01011011101101", "01101010101101", "01101101101101", "10101011011101",
    "10101101101101", "10110101101101", "10110110101101", "11010101101101", "11011011010101", "11011011101101",
    "11101101101101"};
static const long ZERO = 30000;
static mt19937_64 rnd;
static vector<char> u(2 * ZERO);

struct Conf {
  vector<char> cells;  // the visited tape; a cell left of it has not been chosen yet
  long pos;            // -1: on the first unchosen cell
  int state;
  string left;  // the chosen left cells, nearest to the end first
  double score;
  bool out;
};
static string tail(const vector<char> &x, size_t m) {
  string w;
  for (size_t i = x.size() > m ? x.size() - m : 0; i < x.size(); i++) w += char('0' + x[i]);
  return w;
}
// 0: the end stays in the list, 1: it leaves the list, 2: halt at the end.  With `keep`, all readings are stored; without, stop at the first way out.
static int run(const Conf &c, long steps, vector<Conf> *keep, string *haltTape) {
  fill(u.begin(), u.end(), 0);
  copy(c.cells.begin(), c.cells.end(), u.begin() + ZERO);
  long known = ZERO, pos = ZERO + c.pos, top = ZERO + (long)c.cells.size() - 1;
  int q = c.state, mode = rnd() % 3;
  string left = c.left;
  bool near = false, out = false;
  auto choose = [&](int b) { u[--known] = b; left += char('0' + b); };
  for (long n = 0; n < steps; n++) {
    if (pos < known) {
      if (known < 100) break;
      if (mode == 2 ? (rnd() & 1) : mode) {
        choose(rnd() % 8 < 6);
      } else {
        for (char x : string("0101")) choose(x - '0');
        for (int k = rnd() % 9; k > 0; k--) choose(0), choose(1), choose(1);
      }
    }
    int a = u[pos];
    if (q == 5 && !a) {
      if (pos < top) return out;
      if (haltTape) *haltTape = left;
      return 2;
    }
    u[pos] = W[q][a];
    pos += D[q][a];
    q = Q[q][a];
    if (pos > top && (top = pos) > 2 * ZERO - 5) break;
    if (pos > top - 14) {
      near = true;
    } else if (near && pos <= top - 60) {
      near = false;
      string w;
      for (long i = top - 13; i <= top; i++) w += char('0' + u[i]);
      bool o = !LIST.count(w);
      out |= o;
      if (!keep && o) return 1;
      if (keep && top - known < 4000) keep->push_back({vector<char>(u.begin() + known, u.begin() + top + 1), pos - known, q, left, 0, o});
    }
  }
  return out;
}
static double value(const vector<char> &x) {
  static unordered_map<string, double> cache;
  double best = 0;
  for (int m : {27, 36, 45, 54, 63, 72, 84, 96, 110}) {
    if ((int)x.size() < m) break;
    string w = tail(x, m);
    auto it = cache.find(w);
    if (it == cache.end()) {
      Conf c{{}, -1, 0, "", 0, false};
      for (char ch : w) c.cells.push_back(ch - '0');
      int e = 0;
      for (int k = 0; k < 24; k++) {
        c.state = rnd() & 1 ? 3 : 0;
        e += run(c, 30000, nullptr, nullptr) > 0;
      }
      it = cache.emplace(w, e / 24.0).first;
    }
    if (it->second == 0) break;
    best = m / 10.0 + it->second;
  }
  return best;
}
int main(int argc, char **argv) {
  if (argc < 4) return 1;
  int size = atoi(argv[1]);
  double seconds = atof(argv[2]);
  rnd.seed(atoi(argv[3]));
  if (size < 14 || size > (int)END.size()) return 1;
  auto start = chrono::steady_clock::now();
  vector<Conf> pool(1, Conf{{}, -1, 3, "", 0, false});
  for (char x : END.substr(END.size() - size)) pool[0].cells.push_back(x - '0');
  map<string, int> seen;
  long runs = 0, outs = 0;
  auto show = [](string h) { reverse(h.begin(), h.end()); return h; };
  while (chrono::duration<double>(chrono::steady_clock::now() - start).count() < seconds) {
    runs++;
    size_t i = rnd() % pool.size();
    for (int k = rnd() % 8; k > 0; k--) {
      size_t j = rnd() % pool.size();
      if (pool[j].score > pool[i].score) i = j;
    }
    Conf c = pool[rnd() % 50 ? i : 0];
    vector<Conf> found;
    string h;
    if (run(c, 150000, &found, &h) == 2) {
      printf("%d cells: HALT after %ld runs, left tape %s\n", size, runs, show(h).c_str());
      return 0;
    }
    int taken = 0;
    for (Conf &d : found) {
      if (d.out && !outs++) printf("%d cells: out of the list after %ld runs, left tape %s\n", size, runs, show(d.left).c_str());
      int &times = seen[tail(d.cells, 110)];
      if (times >= 5 || taken == 6) continue;
      times++, taken++;
      d.score = value(d.cells) + d.out;
      if (d.score >= pool[rnd() % pool.size()].score || rnd() % 10 == 0) pool.push_back(d);
      if (pool.size() > 4000) pool.erase(pool.begin() + 1 + rnd() % 2000);
    }
  }
  printf("%d cells: no halt in %ld runs, %zu different right ends, %ld readings outside the list\n", size, runs, seen.size(), outs);
}
