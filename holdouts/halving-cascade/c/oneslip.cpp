/* One irregular place in the tidy signal bbbaaabbbaaa..., sent through a row of random tuned walls (section 16 of the README).
 *   ./oneslip RUNS WALLS
 * The signal leaves out d letters after phase p, once.  At every wall what comes out is put in the form
 * "tidy up to phase p, some letters, tidy again from phase q"; the place has died out when the word is tidy from end to end.
 * Prints for every (p, d) the charge that is missing (b as 1, a as -1, modulo 3), the starts and how many died out. */
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
using std::string;
using std::vector;

static char tidy(int phase) { return "bbbaaa"[(phase % 6 + 6) % 6]; }

/* One head of the core in state s into the tape t; the letters handed on are added to out.  False: halt or lost. */
static bool send(vector<char> &t, char s, string &out) {
  int p = 0, n = t.size();
  while (p >= 0) {
    if (p >= n) {
      if (s != 'a' && s != 'b') return false;
      out += s; s = 'f'; p = n - 1;
      continue;
    }
    int v = t[p];
    if (s == 'b') { t[p] = 1 - v; p++; s = v ? 'b' : 'c'; }
    else if (s == 'c' && v) { t[p] = 0; p++; s = 'a'; }
    else if (s == 'c') {
      if (p + 1 >= n || !t[p + 1]) return false;
      t[p] = 1; p--; s = 'f';
    }
    else if (s == 'a' && v) { t[p] = 0; p--; s = 'f'; }
    else if (s == 'a') { t[p] = 1; p++; s = 'b'; }
    else { t[p] = 1; p--; s = v ? 'f' : 'a'; }
  }
  return s == 'f';
}

struct Place { int p, q; string mid; };
enum Kind { DEAD, ALIVE, UNCLEAR };

static Kind read(const string &w, Place &r) {
  int n = w.size(), first = -1, last = -1;
  for (int s = 0; s < 6; s++) {
    bool a = true, b = true;
    for (int k = 0; k < 14; k++) a &= w[k] == tidy(k + s);
    for (int k = n - 30; k < n; k++) b &= w[k] == tidy(k + s);
    if (a) first = s;
    if (b) last = s;
  }
  if (first < 0) return UNCLEAR;
  int e = 0;
  while (e < n && w[e] == tidy(e + first)) e++;
  if (e == n) return DEAD;
  if (last < 0) return UNCLEAR;
  int s = n;
  while (s > 0 && w[s - 1] == tidy(s - 1 + last)) s--;
  if (s < e) s = e;
  r = Place{(e + first) % 6, (s + last) % 6, w.substr(e, s - e)};
  return ALIVE;
}

int main(int argc, char **argv) {
  int runs = argc > 1 ? atoi(argv[1]) : 3000, deep = argc > 2 ? atoi(argv[2]) : 120;
  struct { const char *w; int phase; } W[] = {{"01011", 0}, {"01011", 4}, {"0101001", 0}, {"0101001", 5}, {"0101011", 1},
    {"0101011", 3}, {"0101101", 0}, {"0101101", 4}, {"0101101", 5}, {"0101111", 1}};   // the tuned walls of lean/TidyNine.lean
  std::mt19937 rnd(5);
  int starts[6][6] = {}, dead[6][6] = {}, unclear = 0;
  for (int i = 0; i < runs; i++) {
    int p = rnd() % 6, d = 1 + rnd() % 5;
    Place at;
    string w;
    for (int k = -30; k < 0; k++) w += tidy(p + k);
    for (int k = 0; k < 60; k++) w += tidy(p + d + k);
    if (read(w, at) != ALIVE) return 1;
    starts[p][d]++;
    for (int g = 0; g < deep; g++) {
      auto &x = W[rnd() % 10];
      int before = ((at.p - x.phase) % 6 + 6) % 6 + 18;
      string in, out;
      for (int k = 0; k < before; k++) in += tidy(x.phase + k);
      in += at.mid;
      for (int k = 0, m = 120 + at.mid.size(); k < m; k++) in += tidy(at.q + k);
      int pairs = in.size() / 3 + 12;
      pairs += pairs & 1;
      vector<char> t;
      for (int k = 0; k < 2 * pairs; k++) t.push_back(k & 1);
      for (const char *c = x.w; *c; c++) t.push_back(*c - '0');
      for (int k = 0; k < 60; k++) t.push_back(k & 1);
      Kind r = DEAD;
      for (char c : in) if (!send(t, c, out)) { r = UNCLEAR; break; }
      if (r != UNCLEAR) r = read(out, at);
      if (r == DEAD) dead[p][d]++;
      if (r == UNCLEAR) unclear++;
      if (r != ALIVE) break;
    }
  }
  int sum[2][2] = {};
  for (int p = 0; p < 6; p++) for (int d = 1; d < 6; d++) {
    int c = 0;
    for (int k = 0; k < d; k++) c += tidy(p + k) == 'b' ? 1 : 2;
    printf("phase %d, %d letters missing, charge %d: %d starts, %d died out\n", p, d, c % 3, starts[p][d], dead[p][d]);
    sum[c % 3 != 0][0] += starts[p][d];
    sum[c % 3 != 0][1] += dead[p][d];
  }
  printf("%d walls. neutral: %d of %d died out; charged: %d of %d; unclear %d\n", deep, sum[0][1], sum[0][0], sum[1][1], sum[1][0], unclear);
}
