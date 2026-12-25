// Can a Turing machine halt only on a cell it has never visited?
//
// n-gram closed position set with a third cell value: 2 = never visited, which reads as 0.  A configuration is the state, the
// cell under the head and the n nearest cells on each side; the n-grams that occur farther out are collected on
// the way.  A halt on untouched tape (head cell and all cells on one side never visited) is counted, not
// followed; any other halt makes the check fail.
//
// usage: haltside TM N [MAXCONF]      N <= 32
// prints "n=N CLOSED configurations R<halts on the right> L<halts on the left>"   (exit 0: proved)
//     or "n=N VISITED configurations" (exit 1) or "n=N too many" (exit 2): both prove nothing
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u64;

struct Conf {
  u64 l, r;  // 2 bits per cell, nearest cell in the low bits
  int s, h;
  bool operator==(const Conf &o) const { return l == o.l && r == o.r && s == o.s && h == o.h; }
};
struct Hash {
  size_t operator()(const Conf &k) const {
    u64 x = k.l * 0x9E3779B97F4A7C15ULL;
    x ^= x >> 29;
    x = (x + k.r) * 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 32;
    return x * 31 + k.s * 4 + k.h;
  }
};

static int W[8][2], D[8][2], Q[8][2];                 // written cell, moves right, next state (-1: halt)
static unordered_map<u64, int> grams[2];              // side -> nearest n-1 cells -> set of possible n-th cells
static unordered_map<u64, vector<Conf>> waiting[2];   // configurations whose n-th cell on that side is still open
static unordered_set<Conf, Hash> seen;
static vector<Conf> todo;

static void add(const Conf &k) {
  if (seen.insert(k).second) todo.push_back(k);
}

int main(int argc, char **argv) {
  if (argc < 3) return 3;
  string tm = argv[1];
  int n = atoi(argv[2]);
  size_t most = argc > 3 ? atol(argv[3]) : 4000000;
  for (size_t i = 0, q = 0; i < tm.size(); i += 7, q++)
    for (int b = 0; b < 2; b++) {
      string t = tm.substr(i + 3 * b, 3);
      if (t[0] == '-') { Q[q][b] = -1; continue; }
      W[q][b] = t[0] - '0';
      D[q][b] = t[1] == 'R';
      Q[q][b] = t[2] - 'A';
    }
  const u64 mask = n == 32 ? ~0ULL : (1ULL << (2 * n)) - 1, low = mask >> 2;
  const int top = 2 * (n - 1);
  u64 blank = 0;
  for (int i = 0; i < n; i++) blank |= 2ULL << (2 * i);
  grams[0][blank & low] = grams[1][blank & low] = 1 << 2;
  add({blank, blank, 0, 2});
  long right = 0, left = 0;
  while (!todo.empty()) {
    Conf k = todo.back();
    todo.pop_back();
    if (seen.size() > most) { printf("n=%d too many\n", n); return 2; }
    int a = k.h == 1;
    if (Q[k.s][a] < 0) {
      if (k.h == 2 && k.r == blank) { right++; continue; }
      if (k.h == 2 && k.l == blank) { left++; continue; }
      printf("n=%d VISITED %zu\n", n, seen.size());
      return 1;
    }
    int to = D[k.s][a], back = 1 - to;  // side 1 = right
    u64 ahead = to ? k.r : k.l, behind = to ? k.l : k.r;
    // the farthest cell behind leaves the window: record its n-gram and wake what waited for it
    int bit = 1 << (behind >> top & 3), &g = grams[back][behind & low];
    if (!(g & bit)) {
      g |= bit;
      auto it = waiting[back].find(behind & low);
      if (it != waiting[back].end())
        for (Conf x : vector<Conf>(it->second)) {
          (back ? x.r : x.l) |= behind >> top << top;
          add(x);
        }
    }
    u64 written = ((behind << 2) | W[k.s][a]) & mask, near = ahead >> 2;
    Conf t = to ? Conf{written, near, Q[k.s][a], (int)(ahead & 3)} : Conf{near, written, Q[k.s][a], (int)(ahead & 3)};
    waiting[to][near].push_back(t);
    auto it = grams[to].find(near);
    if (it != grams[to].end())
      for (u64 b = 0; b < 3; b++)
        if (it->second >> b & 1) {
          Conf x = t;
          (to ? x.r : x.l) |= b << top;
          add(x);
        }
  }
  printf("n=%d CLOSED %zu R%ld L%ld\n", n, seen.size(), right, left);
}
