/* Length rules for the right side at fresh left cells (README, "Length rules for the right side").
 *   gaplaw steer K SECONDS SEED   truly reachable right sides: random left tapes, steered toward right sides with a K-cell piece not seen before.  Checks the rules at every
 *                                 fresh visit and stops at a break or a halt (printing the left tape).
 *   gaplaw step SECONDS SEED      random right sides that obey the rules, head at a fresh cell in either row, random left tape, run to the next fresh visit: counts the
 *                                 starts whose whole new right side breaks a rule, and the halts.  A halt here is not a halt of the machine: the right side need not be reachable. */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u;
static u x;
static u rnd() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
enum { O = 700, N = 2200 };
static char t[N + 9];
static long judged; /* 0001s met after a 11 */

/* cells [s,b): 0 = the rules hold, 1 = front, 2 = 0001, 3 = 00001, 4 = 0001 after a 1111, 5 = 11100, 6 = 00111.  left = row goL (s is the first cell on the right); else goR, with s-1 the unread cell */
static int rules(int s, int b, bool left) {
  vector<int> g; /* gaps since the last 11, or since the front */
  vector<int> before; /* the 00-gaps between the last two 11s */
  bool had = false, have = false;
  int w1 = 0, w2 = 0, w3 = 0; /* the last three walls, by their second cells */
  int run = 1, last = s; /* last: second cell of the last 11 */
  for (int i = s + 1; i < b; i++) {
    if (t[i] != t[i - 1]) {
      run++;
      if (run == 2 && t[i] && g.size() > (have || left ? 0 : 1) && g.back() == 1) { /* 0001 */
        size_t n = g.size(), f = 0;
        if (!have) return 1;
        while (g[f] != 1) f++;
        judged++;
        if (n >= 2 && g[n - 2] == 1) return 3;
        if (f < n - 1) return 2; /* a second 0001 */
        if (last - s >= 3 && t[last - 2] && t[last - 3]) return 4;
        if (!((n == 2 && g[0] % 4 == 0) || (n == 3 && g[1] == 3 && g[0] % 4 == 2 && g[0] >= 10))) return 2;
      }
      continue;
    }
    if (!t[i] && w1 && t[w1] && i - w1 == 2 && w2 && w1 - w2 == 1 && w3) { /* 11100, with a wall before it */
      int d = w2 - w3;
      if (!t[w3] || d % 4 != 1 || d < 5) return 5;
    }
    w3 = w2; w2 = w1; w1 = i;
    if (t[i] && w2 && i - w2 == 1 && w3 && !t[w3] && w2 - w3 == 2 && !(had && before.size() == 1 && before[0] % 4 == 0)) return 6; /* 00111 */
    if (t[i]) {
      if (!have) {
        size_t n = g.size();
        bool ok = left ? t[s] == 1 && ((n == 0 && run % 2 == 1 && run >= 3) || (n >= 1 && g[0] >= 6))
                       : t[s] == 0 && n >= 1 && g[0] == 1 && ((n == 1 && run >= 4) || (n >= 2 && g[1] >= 5));
        if (!ok) return 1;
      }
      had = have; before = g;
      have = true;
      last = i;
      g.clear();
    } else g.push_back(run);
    run = 1;
  }
  return 0;
}

/* one move; returns 0 halt, 1 no new boundary, 2 the head now stands on an unread cell in goR (after L3, R5).  read = leftmost cell read */
static int move(int &p, bool &left, int &read) {
  read = p;
  if (left) {
    if (!t[p - 1]) { t[p - 1] = 1; left = false; read = p - 1; return 1; }
    if (!t[p - 2]) { t[p - 2] = 1; t[p - 1] = 0; p -= 2; read = p; return 1; }
    t[p - 1] = t[p - 2] = 0; p -= 3; left = false; read = p + 1; return 2;
  }
  if (t[p] != t[p + 1]) { t[p] ^= 1; t[p + 1] ^= 1; p += 2; return 1; }
  if (t[p]) { t[p + 1] = 0; left = true; return 1; }
  if (!t[p + 2]) { t[p] = t[p + 2] = 1; left = true; return 1; }
  int j = 0;
  while (t[p - 1 - j]) j++;
  read = p - 2 - j;
  if (!t[p - 2 - j]) return 0;
  t[p] = t[p + 1] = 1; t[p - 1 - j] = 1; p -= j + 3; read = p + 1;
  return 2;
}
static double now() { return (double)clock() / CLOCKS_PER_SEC; }

struct State { string R, L; bool left; };
static int steer(int K, double T) {
  vector<char> seen((u)1 << K);
  vector<State> pool{{"", "", false}};
  long runs = 0, visits = 0, pieces = 0;
  while (now() < T) {
    size_t n = pool.size(), i = rnd() & 1 ? n - 1 - rnd() % (n < 200 ? n : 200) : rnd() % n;
    State s = pool[i];
    if (s.R.size() > 1000) continue;
    runs++;
    int q = 40 + rnd() % 180, p = s.left || s.R.empty() ? O : O - 1, far = O + s.R.size();
    memset(t, 0, sizeof t);
    for (int a = 0; a < O; a++) t[a] = (int)(rnd() % 256) < q;
    for (size_t a = 0; a < s.R.size(); a++) t[O + a] = s.R[a] - 48;
    string L0(t, t + O);
    bool left = s.left;
    int low = left || s.R.empty() ? O : O - 1, read;
    if (s.R.empty()) low = p;
    for (int a = 0; a < 4000 && p > 40 && p < N - 10; a++) {
      int r = move(p, left, read);
      if (!r) {
        printf("HALT, left tape outward from the head: %s", s.L.c_str());
        for (int b = O - 1; b >= read; b--) putchar(48 + L0[b]);
        puts("");
        return 1;
      }
      if (p + 3 > far) far = p + 3;
      if (read >= low) continue;
      low = read;
      if (!(r == 2 || (left && p == low))) continue;
      visits++;
      int st = r == 2 ? p + 1 : p, k = rules(st, far, left);
      if (k) { printf("rule %d broken: %c ", k, left ? 'L' : 'R'); for (int b = st; b < far; b++) putchar(48 + t[b]); puts(""); return 1; }
      u z = 0;
      bool nw = false;
      for (int b = st; b < far + K; b++) { z = (z * 2 + t[b]) & (((u)1 << K) - 1); if (b - st >= K - 1 && !seen[z]) { seen[z] = 1; pieces++; nw = true; } }
      if (nw) {
        State w{"", s.L, left};
        for (int b = st; b < far; b++) w.R += char(48 + t[b]);
        while (w.R.size() && w.R.back() == '0') w.R.pop_back();
        for (int b = O - 1; b >= st; b--) w.L += char(48 + L0[b]);
        pool.push_back(w);
      }
    }
  }
  printf("steer %d: runs %ld, fresh visits %ld, different pieces %ld, right sides kept %zu, 0001s judged %ld: no rule broken, no halt\n", K, runs, visits, pieces, pool.size(), judged);
  return 0;
}

static int step(double T) {
  enum { LEN = 64 };
  long runs = 0, visits = 0, halts = 0, broken[7] = {0};
  while (now() < T) {
    memset(t, 0, sizeof t);
    int q = 60 + rnd() % 140, wall = 60 + rnd() % 80, e = O;
    for (int a = O - 300; a < O; a++) t[a] = (int)(rnd() % 256) < q;
    bool left = rnd() & 1; /* row goR: the unread cell is O-1 */
    while (e < O + LEN) {
      t[e] = e == O ? left : (int)(rnd() % 256) < wall ? t[e - 1] : !t[e - 1];
      e++;
      bool bad = rules(O, e, left) != 0;
      if (!bad) { /* before the first 11: the front rule must still be possible */
        int zeros = 0, first = 0;
        bool h = false;
        for (int a = O + 1; a < e && !h; a++) if (t[a] == t[a - 1]) { if (t[a]) h = true; else if (++zeros == (left ? 1 : 2)) first = a - O; }
        bad = !h && (left ? zeros && first < 6 : (e > O + 1 && t[O + 1]) || (zeros > 1 && first < 6));
      }
      if (bad) e = e - 4 > O + 1 ? e - 4 : O + 1;
    }
    runs++;
    string R;
    for (int a = O; a < e; a++) R += char(48 + t[a]);
    int p = left ? O : O - 1, low = O, far = O, read;
    string start = left ? "L " : t[O - 1] ? "R 1 " : "R 0 ";
    for (int a = 0; a < 4000 && p > O - 140 && p < O + LEN - 4; a++) {
      if (p + 3 > far) far = p + 3;
      int r = move(p, left, read);
      if (!r) { halts++; printf("halt from right side %s%s\n", start.c_str(), R.substr(0, far - O).c_str()); break; }
      if (read >= low) continue;
      low = read;
      if (r == 2 || (left && p == low)) { visits++; broken[rules(r == 2 ? p + 1 : p, far > e ? far : e, left)]++; break; }
    }
  }
  printf("step: right sides %ld, reached a fresh cell %ld, halts %ld, rules broken: front %ld, 0001 %ld, 00001 %ld, 1111 %ld, 11100 %ld, 00111 %ld\n", runs, visits, halts, broken[1], broken[2], broken[3], broken[4], broken[5], broken[6]);
  return 0;
}
int main(int c, char **v) {
  if (c < 4) return 2;
  bool s = !strcmp(v[1], "steer");
  x = 88172645463325252ull + 977 * atoll(v[s ? 4 : 3]);
  return s ? steer(atoi(v[2]), atof(v[3])) : step(atof(v[2]));
}
