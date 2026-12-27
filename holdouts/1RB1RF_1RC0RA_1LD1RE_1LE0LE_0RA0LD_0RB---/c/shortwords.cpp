// Every short word behind a first run of k pairs 01 (README, "All short words, and the exact carry").
//
// The machine is the map e on words with nine rules (lean/RoundRules.lean); a round is x -> R(x) = e(1x).
//
//   shortwords pairs LEN KMAX   for every word t of up to LEN cells that does not start with a pair: 1 + the largest k <= KMAX for which
//                               (01)^k t halts within 12 rounds (0: no such k), and the number of those k
//   shortwords test LEN KMAX    the condition good(x) below, for every (01)^k t with 1 <= k <= KMAX: how many words satisfy it, how many of
//                               those halt or lose it in one round; then the same condition on 30,000 round starts from all-zero lists
//
// good(x) follows the round exactly: a place gets h hits and then one event t (R(x) = e(1x), D(x) = e(001x) or F(x) = e(0x)). It asks for a
// number at each place: a pair pays 2, a digit d costs 3d and multiplies what is needed behind it by 3. A mark is fine if the number
// behind it is small against h; if h hits do not finish it, the number behind it must be 0.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <unordered_map>
using std::max;
using std::min;
using std::string;
struct Halt {};

bool at(const string &x, size_t p, const char *w) {  // w stands at p; 0s follow the word for ever
  for (size_t i = 0; w[i]; i++)
    if ((p + i < x.size() ? x[p + i] : '0') != w[i]) return false;
  return true;
}
string rest(const string &x, size_t p) { return p < x.size() ? x.substr(p) : string(); }
void trim(string &x) { while (!x.empty() && x.back() == '0') x.pop_back(); }

string e(string x) {
  string o;
  size_t p = 0;
  for (;;) {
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
string turn(const string &x) {  // R(x), by R((01)^k y) = (01)^k R(e^k(y))
  size_t k = 0;
  while (x.compare(2 * k, 2, "01") == 0) k++;
  string y = x.substr(2 * k), head = x.substr(0, 2 * k);
  for (size_t i = 0; i < k; i++) y = e(y);
  y = head + (y.compare(0, 2, "01") == 0 ? turn(y) : e("1" + y));
  trim(y);
  return y;
}

struct Room { int h; char t; };
const int INF = 1 << 28;
std::unordered_map<string, int> memo;
Room behind(Room c, int d) {
  int q = (c.h + d) / 3, z = (c.h + d) % 3;
  if (c.t == 'R') return z == 0 ? Room{q, 'R'} : z == 1 ? Room{q, 'D'} : Room{q + 1, 'D'};
  if (c.t == 'D') return z == 0 ? Room{q, 'D'} : z == 1 ? Room{q, 'R'} : Room{q, 'F'};
  return z == 2 ? Room{q, 'F'} : Room{q, 'R'};
}
int need(Room c, string x) {
  trim(x);
  if (x.empty()) return 0;
  if (x[0] == '1') return INF;
  string key = std::to_string(c.h) + c.t + x;
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  int v = INF;
  if (at(x, 0, "01")) {
    int w = need(c.t == 'R' ? Room{c.h + 1, 'R'} : c.t == 'D' ? Room{c.h, 'R'} : Room{c.h, 'D'}, rest(x, 2));
    if (w < INF) v = max(0, w - 2);
  } else {
    static const char *D[] = {"0001", "0011", "0010"};
    for (int d = 0; d < 3; d++)
      if (at(x, 0, D[d])) { int w = need(behind(c, d), rest(x, 4)); if (w < INF) v = min(v, 3 * w + 3 * d); }
    if (x.find('1', 3) == string::npos) v = 0;
    else if (!at(x, 0, "0001")) {
      // a mark of p cells, finished after k hits by the event t on the rest
      auto mark = [&](char t, int p, int times, int add, int k) {
        int q = need({0, t}, rest(x, p));
        if (q < INF && times * q <= 2 * c.h + add && (c.h >= k || q == 0)) v = 0;
      };
      if (at(x, 0, "000")) mark('D', 3, 1, 1, 2);
      else {
        if (!at(x, 3, "1")) mark('D', 3, 1, 3, 1);
        if (at(x, 3, "11")) mark('R', 5, 3, -3, 2);
        if (at(x, 3, "10")) mark('F', 5, 3, -5, 2);
        if (at(x, 3, "00")) mark('F', 5, 3, -3, 1);
      }
    }
  }
  return memo[key] = v;
}
bool good(const string &x) { memo.clear(); return need({0, 'R'}, x) == 0; }

string pairs(int k) { string x; while (k-- > 0) x += "01"; return x; }

int main(int argc, char **argv) {
  if (argc < 4) { puts("usage: shortwords pairs|test LEN KMAX"); return 1; }
  bool test = !strcmp(argv[1], "test");
  int len = atoi(argv[2]), kmax = atoi(argv[3]);
  long n = 0, in = 0, lost = 0, halts = 0;
  for (int l = 1; l <= len; l++)
    for (long b = 0; b < 1L << (l - 1); b++) {
      string t;
      for (int i = l - 2; i >= 0; i--) t += (b >> i & 1) ? '1' : '0';
      t += '1';
      if (t[0] == '1' || t.compare(0, 2, "01") == 0) continue;
      if (!test) {
        int last = 0, count = 0;
        for (int k = 0; k <= kmax; k++) {
          string x = pairs(k) + t;
          try { for (int i = 0; i < 12; i++) x = turn(x); } catch (Halt &) { last = k + 1; count++; }
        }
        printf("%s %d %d\n", t.c_str(), last, count);
        continue;
      }
      if (t.find("111") != string::npos) continue;  // never accepted
      for (int k = 1; k <= kmax; k++) {
        string x = pairs(k) + t;
        n++;
        if (!good(x)) continue;
        in++;
        try {
          string y = turn(x);
          if (!good(y)) { lost++; printf("lost  %s  %s\n", x.c_str(), y.c_str()); }
        } catch (Halt &) { halts++; printf("halts %s\n", x.c_str()); }
      }
    }
  if (!test) return 0;
  printf("words: %ld, condition satisfied: %ld, lost after one round: %ld, halts in that round: %ld\n", n, in, lost, halts);
  std::mt19937_64 rnd(5);
  long rounds = 0, bad = 0;
  for (int i = 0; i < 3000; i++) {
    int m = 2 + rnd() % 8, w = 1 + rnd() % 6;
    string x = pairs(1 + rnd() % 40);
    for (int j = 0; j < m; j++) { x += "0001"; if (rnd() % 2) x += pairs(rnd() % w); }
    if (rnd() % 2) x += "001";
    for (int k = 0; k < 10; k++) { rounds++; bad += !good(x); x = turn(x); }
  }
  printf("round starts from all-zero lists: %ld, condition not satisfied: %ld\n", rounds, bad);
}
