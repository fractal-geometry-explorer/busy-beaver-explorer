// How many states must an automaton for the right side have, if any left tape is allowed?
//
// Machine 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD, started in D at the right end of any left tape. Suppose a closed set of tapes keeps the left
// side in any way and knows of the right side only the state of a finite automaton that has read it from the far end towards the head.
// If the run can reach a tape whose right side is p u (u at the far end), and the same tape with p v in its place halts, then u and v must lead to
// different states. This program collects such pairs from random left tapes and looks for a large set of words that must all differ.
//
//   rightsplit LEN SECONDS SEED > witness.txt     words of up to LEN cells; prints the set and one witness for each pair
//
// A witness line is: u v state-letter steps left-bits left-bits-2. Words are written from the far end. Run the machine for that many steps on the left tape
// (bits read from the head outwards), and its right side ends in u; exchange u for v and go on with the second list of left bits: it halts.
// py/rightsplit.py checks the file with a separate simulator.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using std::string;
using std::vector;
static const int W[6][2] = {{1, 0}, {1, 1}, {0, 1}, {1, 0}, {1, 0}, {1, 0}};
static const int Rt[6][2] = {{1, 1}, {0, 0}, {0, 0}, {1, 1}, {1, 0}, {0, 0}};
static const int To[6][2] = {{1, 3}, {2, 1}, {-1, 3}, {0, 4}, {3, 5}, {4, 3}};
std::mt19937_64 rnd;
struct Conf {
  vector<char> left, right;  // nearest cell at the back; right.back() is the cell under the head
  int state = 3, steps = 0;
  string bits;  // left cells read so far
};
bool step(Conf &c) {  // false: halt. Unread left cells are drawn at random and noted.
  int r = c.right.empty() ? 0 : c.right.back(), s = c.state;
  if (To[s][r] < 0) return false;
  if (!c.right.empty()) c.right.pop_back();
  if (Rt[s][r]) c.left.push_back(W[s][r]);
  else {
    c.right.push_back(W[s][r]);
    int l;
    if (c.left.empty()) { l = rnd() & 1; c.bits += char('0' + l); }
    else { l = c.left.back(); c.left.pop_back(); }
    c.right.push_back(l);
  }
  c.state = To[s][r];
  c.steps++;
  return true;
}
struct Seen { Conf c; };
int main(int argc, char **argv) {
  if (argc < 4) { puts("usage: rightsplit LEN SECONDS SEED"); return 1; }
  size_t len = atoi(argv[1]);
  long secs = atoi(argv[2]), t0 = time(0);
  rnd.seed(atoi(argv[3]));
  const size_t KEEP = 3000;
  std::map<string, int> id;
  vector<string> word;
  vector<vector<Conf>> seen;
  while (time(0) - t0 < secs / 4) {
    Conf c;
    for (int t = 50 + rnd() % 1500; t-- && c.right.size() < 60;) {
      if (!step(c)) { fprintf(stderr, "a left tape halts: %s\n", c.bits.c_str()); return 0; }
      if (rnd() % 40) continue;
      size_t z = 0;
      while (z < c.right.size() && !c.right[z]) z++;
      string u;
      for (size_t k = 0; z + k + 1 < c.right.size() && k < len; k++) {
        u += char('0' + c.right[z + k]);
        auto it = id.find(u);
        if (it == id.end()) { it = id.emplace(u, word.size()).first; word.push_back(u); seen.emplace_back(); }
        auto &v = seen[it->second];
        Conf d = c;
        d.right.erase(d.right.begin(), d.right.begin() + z + k + 1);
        if (v.size() < KEEP) v.push_back(d); else v[rnd() % KEEP] = d;
      }
    }
  }
  int n = word.size();
  std::map<std::pair<int, int>, string> wit;
  auto differ = [&](int i, int j, int tries) {
    auto key = std::minmax(i, j);
    if (wit.count(key)) return true;
    while (tries--) {
      int x = i, y = j;
      if (rnd() & 1) std::swap(x, y);
      const Conf &a = seen[x][rnd() % seen[x].size()];
      Conf d = a;
      d.bits.clear();
      d.right.clear();
      for (char ch : word[y]) d.right.push_back(ch - '0');
      d.right.insert(d.right.end(), a.right.begin(), a.right.end());
      for (int t = 0; t < 400; t++)
        if (!step(d)) {
          wit[key] = word[x] + " " + word[y] + " " + char('A' + a.state) + " " + std::to_string(a.steps) + " " + (a.bits.empty() ? "-" : a.bits) + " " + (d.bits.empty() ? "-" : d.bits);
          return true;
        }
    }
    return false;
  };
  while (time(0) - t0 < secs / 2) { int i = rnd() % n, j = rnd() % n; if (i != j) differ(i, j, 3); }
  vector<int> best, cur, degree(n);
  for (auto &p : wit) { degree[p.first.first]++; degree[p.first.second]++; }
  while (time(0) - t0 < secs) {
    if (cur.empty() || rnd() % 2000 == 0) { cur.assign(1, rnd() % n); }
    int u = rnd() % n, bad = -1, miss = 0;
    for (int k = rnd() % 8; k--;) { int w = rnd() % n; if (degree[w] > degree[u]) u = w; }  // prefer words with many known pairs
    for (int x : cur) {
      if (x == u) { miss = 9; break; }
      if (!wit.count(std::minmax(u, x))) { bad = x; if (++miss > 1) break; }
    }
    if (miss > 1) continue;
    if (miss == 1 && !differ(u, bad, 40)) {
      if (rnd() % 2) *std::find(cur.begin(), cur.end(), bad) = u;
      continue;
    }
    cur.push_back(u);
    if (cur.size() > best.size()) best = cur;
  }
  fprintf(stderr, "words of up to %zu cells: %d seen, %zu pairs that must differ, largest set found %zu\n", len, n, wit.size(), best.size());
  printf("# %zu words that must lead to %zu different states\n", best.size(), best.size());
  for (size_t i = 0; i < best.size(); i++)
    for (size_t j = 0; j < i; j++) printf("%s\n", wit[std::minmax(best[i], best[j])].c_str());
}
