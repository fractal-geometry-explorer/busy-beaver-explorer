/* endsystem: what lies behind a long block of 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA, as a system of its own.
 * Lean's `shield` (lean/Forever.lean): a block of two or more shields what is left of it, so the tape Y behind a long block
 * (cells up to the blank end) only sees the state, A or D, in which the wall arrives.  One arrival turns Y into another
 * tape and costs the block up to 2 blocks (or gives some), or the machine halts.
 *
 *   endsystem search DEPTH MAX [Y]       all input words up to DEPTH from Y (default: blank): prints the first halting one
 *   endsystem random SEED LEN SECONDS    random inputs, LEN per run, from the blank end
 * Build: g++ -O2 -std=c++17 -o endsystem endsystem.cpp        Trust level: trusted computation.
 */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using std::string;
static const char *TM = "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA";
static int W[6][2], DR[6][2], NX[6][2];
enum Out { HALT, BACK, LONG, BAD };

/* One arrival in state st at y behind a long block; out = the tape behind the block afterwards, cost in blocks. */
static Out arrive(const string &y, int st, string &out, int &cost) {
  const int M = 30;
  const long CAP = 2000000;
  static string t;
  t.clear();
  for (int k = 0; k < M; k++) t += (M - k) % 3 == 0 ? '1' : '0';
  t += y;
  int x = M;
  for (long n = 0; n < CAP; n++) {
    if (x + 1 >= (int)t.size()) t += "00";
    if (x == M - 6) {
      if ((st != 3 && st != 5) || t[x] != '1' || t[x + 1] != '1') return BAD;
      size_t p = x + 2;
      cost = 2;
      while (t.compare(p, 3, "011") == 0) p += 3, cost--;
      out = t.substr(p);
      while (!out.empty() && out.back() == '0') out.pop_back();
      return BACK;
    }
    int b = t[x] - '0';
    if (NX[st][b] < 0) return HALT;
    t[x] = '0' + W[st][b];
    x += DR[st][b];
    st = NX[st][b];
  }
  return LONG;
}

static void search(int depth, size_t mx, const string &y0) {
  std::unordered_map<string, std::pair<string, char>> par{{y0, {"", 0}}};
  std::vector<string> cur{y0};
  bool shown = false;
  for (int d = 1; d <= depth && !cur.empty() && par.size() < mx; d++) {
    std::vector<string> nx;
    long halts = 0, other = 0;
    for (auto &y : cur)
      for (char q : {'A', 'D'}) {
        string o;
        int j;
        Out r = arrive(y, q - 'A', o, j);
        if (r == BACK) {
          if (par.emplace(o, std::make_pair(y, q)).second) nx.push_back(o);
        } else if (r == HALT) {
          halts++;
          if (!shown) {
            string w(1, q), z = y;
            while (par[z].second) w = par[z].second + w, z = string(par[z].first);
            printf("halting input %s, last tape %s\n", w.c_str(), y.c_str());
            shown = true;
          }
        } else other++;
      }
    printf("depth %d: %zu new tapes, %ld halts, %ld neither back nor halted\n", d, nx.size(), halts, other);
    cur.swap(nx);
  }
}

static void rnd(int seed, int len, double sec) {
  std::mt19937_64 g(seed);
  long runs = 0, arr = 0, halts = 0, other = 0, cost = 0;
  std::map<int, int> at;
  clock_t t0 = clock();
  while (double(clock() - t0) / CLOCKS_PER_SEC < sec) {
    string y, o;
    runs++;
    for (int i = 0, j = 0; i < len; i++) {
      Out r = arrive(y, (g() >> 20 & 1) ? 0 : 3, o, j);
      arr++;
      if (r == HALT) { halts++; at[i / 50 * 50]++; break; }
      if (r != BACK) { other++; break; }
      cost += j;
      y = o;
    }
  }
  printf("%ld runs of up to %d arrivals, %ld arrivals, %ld halts, %ld neither back nor halted, %.4f blocks per arrival\n",
         runs, len, arr, halts, other, double(cost) / arr);
  for (auto &a : at) printf("  %d halts in arrivals %d to %d\n", a.second, a.first + 1, a.first + 50);
}

int main(int c, char **v) {
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *t = TM + 7 * s + 3 * b;
      NX[s][b] = t[2] == '-' ? -1 : t[2] - 'A';
      W[s][b] = t[0] - '0';
      DR[s][b] = t[1] == 'R' ? 1 : -1;
    }
  if (c > 3 && !strcmp(v[1], "search")) search(atoi(v[2]), atol(v[3]), c > 4 ? v[4] : "");
  else if (c > 4 && !strcmp(v[1], "random")) rnd(atoi(v[2]), atoi(v[3]), atof(v[4]));
  else return puts("usage: see the top of this file"), 1;
}
