// A condition on round starts that carries a number along with every mark (README, "A number carried with every mark").
//
// The machine is the map e on words with nine rules (lean/RoundRules.lean); a round is x -> R(x) = e(1x). Behind a digit or a pair a
// round acts on the rest of the word by some hits e, then by one event: R(x) = e(1x), D(x) = e(001x), F(x) = e(0x), or no event.
//
//  Room{r,d,f}  a lower bound on the hits that come before the event, for each kind of event that is possible (NO = impossible)
//  need(c, x)   the least number of pairs that must still arrive in front of x if it is to stay safe; INF = not safe
//    pair 01:              one hit more, and one pair less needed
//    digit 0001,0011,0010: hits are divided by 3, what is needed behind it is multiplied by 3, plus 0, 2, 4
//    unfinished mark:      if the hits run out there, the word that the event leaves is looked at in the same way (outcome),
//                          to a depth of DEPTH events
//  A round start x satisfies the condition if need({0, NO, NO}, x) = 0.
//
//   marknumber SEED SECONDS [words|lists]
//     words  random words: how many satisfy the condition, and how many of those halt or lose the condition in one round
//     lists  12 rounds from random all-zero lists: how many round starts do not satisfy it
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <unordered_map>
using std::max;
using std::min;
using std::string;

struct Halt {};
const int INF = 1 << 28, NO = 99999, DEPTH = 2;
int depth = 0;
std::unordered_map<string, int> memo;

bool at(const string &x, size_t p, const char *w) {  // w stands at p; 0s follow the word for ever
  for (size_t i = 0; w[i]; i++)
    if ((p + i < x.size() ? x[p + i] : '0') != w[i]) return false;
  return true;
}
string rest(const string &x, size_t p) { return p < x.size() ? x.substr(p) : string(); }
bool blank(const string &x, size_t p) { return x.find('1', p) == string::npos; }
void trim(string &x) { while (!x.empty() && x.back() == '0') x.pop_back(); }

string e(string x) {
  string o;
  size_t p = 0;
  for (;;) {
    if (o.size() > 200000) throw Halt();  // never reached in these tests
    if (at(x, p, "000")) return o + "001" + rest(x, p + 3);
    if (at(x, p, "0011")) return o + "0010" + rest(x, p + 4);
    if (at(x, p, "01")) { o += "01"; p += 2; }
    else if (at(x, p, "0010")) { o += "0001"; p += 4; }
    else if (at(x, p, "1000")) { o += "0101"; p += 4; }
    else if (at(x, p, "101")) { o += "01"; x = "1" + e(rest(x, p + 3)); p = 0; }
    else if (at(x, p, "10011")) return o + "01000" + rest(x, p + 5);
    else if (at(x, p, "10010")) { o += "01"; x = "001" + e(rest(x, p + 5)); p = 0; }
    else throw Halt();
  }
}

struct Room { int r, d, f; };
int need(Room c, string x);

int outcome(const string &y) {  // least g such that g pairs in front of y are enough
  if (depth > DEPTH) return 0;
  depth++;
  int g = 0;
  while (g <= 40 && need({g, NO, NO}, y) > g) g++;
  depth--;
  return g <= 40 ? g : INF;
}
int events(Room c, const string &w) {  // what the events possible right now ask for
  int v = 0, g;
  if (c.r == 0) { if ((g = outcome(e("1" + w))) == INF) return INF; if (g) v = max(v, 3 * g + 3); }
  if (c.d == 0) { if ((g = outcome(e("001" + w))) == INF) return INF; if (g) v = max(v, g + 2); }
  if (c.f == 0) { if ((g = outcome(e("0" + w))) == INF) return INF; if (g) v = max(v, g - 1); }
  return v;
}
int less(int c, int k) { return c == NO ? NO : max(0, c - k); }
int mark(Room c, const string &w) {
  try {
    int v = 0;
    if (c.r || c.d || c.f) {
      v = need({less(c.r, 1), less(c.d, 1), less(c.f, 1)}, e(w));
      if (v == INF) return INF;
      v = max(0, v - 2);
    }
    return max(v, events(c, w));
  } catch (Halt &) { return INF; }
}
int least(int t, int z) { return t <= z ? 0 : (t - z + 2) / 3; }  // least q with 3q + z >= t
Room behind(Room c, int d) {                                      // the room behind a digit d
  Room o{NO, NO, NO};
  if (c.r < NO) { int t = c.r + d; o.r = min(o.r, least(t, 0)); o.d = min(o.d, min(least(t, 1), least(t, 2) + 1)); }
  if (c.d < NO) { int t = c.d + d; o.d = min(o.d, least(t, 0)); o.r = min(o.r, least(t, 1)); o.f = min(o.f, least(t, 2)); }
  if (c.f < NO) { int t = c.f + d; o.r = min(o.r, min(least(t, 0), least(t, 1))); o.f = min(o.f, least(t, 2)); }
  return o;
}
int digit(Room c, const string &x, int d) {
  int v = need(behind(c, d), rest(x, 4));
  if (v >= INF / 3) return INF;
  v = 3 * v + 2 * d;
  int k = min(c.r, min(c.d, c.f));
  if (blank(x, 4) || k > 0) return v;
  try {
    int w = events(c, x);
    return w == INF ? INF : max(v, w);
  } catch (Halt &) { return INF; }
}
int need(Room c, string x) {
  trim(x);
  if (x.empty()) return 0;
  if (x[0] == '1') return INF;
  string key = std::to_string(c.r) + "," + std::to_string(c.d) + "," + std::to_string(c.f) + ":" + x;
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  int v = INF;
  if (at(x, 0, "01")) {
    int w = need({min(c.r < NO ? c.r + 1 : NO, c.d), c.f, NO}, rest(x, 2));
    if (w != INF) v = max(0, w - 1);
  } else {
    static const char *D[] = {"0001", "0011", "0010"};
    for (int d = 0; d < 3; d++)
      if (at(x, 0, D[d])) v = min(v, digit(c, x, d));
    if (v > 0 && at(x, 0, "00")) v = min(v, blank(x, 3) ? 0 : mark(c, x));
  }
  return memo[key] = v;
}
bool good(const string &x) { memo.clear(); return need({0, NO, NO}, x) == 0; }

int main(int argc, char **argv) {
  if (argc < 3) { puts("usage: marknumber SEED SECONDS [words|lists]"); return 1; }
  std::mt19937_64 rnd(atoi(argv[1]));
  long stop = time(0) + atoi(argv[2]);
  auto pairs = [](string &x, int w) { while (w-- > 0) x += "01"; };
  if (argc > 3 && !strcmp(argv[3], "lists")) {
    long rounds = 0, bad = 0;
    while (time(0) < stop) {
      string x;
      int n = 2 + rnd() % 8, m = 1 + rnd() % 6;
      pairs(x, rnd() % 40);
      for (int i = 0; i < n; i++) { x += "0001"; if (rnd() % 2) pairs(x, rnd() % m); }
      if (rnd() % 2) x += "001";
      trim(x);
      for (int k = 0; k < 12 && x.size() < 500; k++) { rounds++; bad += !good(x); x = e("1" + x); trim(x); }
    }
    printf("round starts from all-zero lists: %ld, condition not satisfied: %ld\n", rounds, bad);
    return 0;
  }
  static const char *T[] = {"0001", "0011", "0010", "000", "001", "0", "1"};
  long tried = 0, in = 0, lost = 0, halts = 0;
  while (time(0) < stop) {
    string x;
    int n = 1 + rnd() % 8, mode = rnd() % 3, zeros = rnd() % 5;
    for (int i = 0; i < n; i++) {
      pairs(x, i == 0 ? (rnd() % 2 ? rnd() % 60 : rnd() % 8) : rnd() % 3 == 0 ? 0 : rnd() % 3 ? rnd() % 4 : rnd() % 25);
      x += T[i < zeros ? 0 : i == zeros ? 3 + rnd() % 2 : mode == 0 ? rnd() % 7 : rnd() % 3 ? 0 : rnd() % 5];
    }
    pairs(x, rnd() % 3 ? 0 : rnd() % 6);
    if (rnd() % 2) x += "001";
    trim(x);
    tried++;
    if (!good(x)) continue;
    in++;
    try {
      string y = e("1" + x);
      trim(y);
      if (!good(y)) { lost++; printf("lost  %s  %s\n", x.c_str(), y.c_str()); }
    } catch (Halt &) { halts++; printf("halts %s\n", x.c_str()); }
  }
  printf("random words: %ld, condition satisfied: %ld, lost after one round: %ld, halts in that round: %ld\n", tried, in, lost, halts);
}
