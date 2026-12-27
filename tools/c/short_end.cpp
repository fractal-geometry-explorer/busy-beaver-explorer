// Does the run of a machine from blank tape ever reach the exits of its WallProof.lean (written by tools/py/dfapair_exit.py)?
// Reads the turns from Wall.lean, runs the machine directly, and reports the last step at which `ShortEnd` holds: the head has
// at most N cells between itself and the blank tape on the near side, and the situation is not one of the turns.
//   g++ -O2 -o short_end tools/c/short_end.cpp && ./short_end MACHINE END N STEPS path/to/lean/Wall.lean
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

struct Turn { int st, h; string far, near; };

static string cells(const string &s, size_t &at) {  // the next [true, false, ...]
  size_t a = s.find('[', at), b = s.find(']', a);
  string out;
  for (size_t i = a; i < b; i++) if (s[i] == 't') out += '1'; else if (s[i] == 'f') out += '0';
  at = b;
  return out;
}

int main(int argc, char **argv) {
  if (argc != 6) return fprintf(stderr, "usage: short_end MACHINE END N STEPS Wall.lean\n"), 2;
  string m = argv[1];
  bool right = argv[2][0] == 'R';
  long n_short = atol(argv[3]), steps = (long)atof(argv[4]);
  stringstream file;
  file << ifstream(argv[5]).rdbuf();
  string text = file.str();
  text = text.substr(text.find("def turns"));
  text = text.substr(0, text.find("/--"));
  vector<Turn> turns;
  for (size_t i = text.find("⟨."); i != string::npos; i = text.find("⟨.", i)) {
    Turn t;
    size_t at = i + string("⟨.").size();
    t.st = text[at] - 'A';
    t.h = text[at + 3] == 't';
    t.far = cells(text, at);
    t.near = cells(text, at);
    while (!t.near.empty() && t.near.back() == '0') t.near.pop_back();
    turns.push_back(t);
    i = at;
  }
  int w[12], d[12], x[12];
  for (int k = 0; k < 12; k++) {
    const char *q = &m[(k / 2) * 7 + (k % 2) * 3];
    x[k] = *q == '-' ? -1 : q[2] - 'A';
    w[k] = q[0] == '1';
    d[k] = (q[1] == 'R') == right ? 1 : -1;  // the near side is on the right here
  }
  const long size = 1L << 28;
  vector<unsigned char> t(size);
  long p = size / 2, end = p - 1, near = 0, exits = 0, last = -1;
  int s = 0;
  set<size_t> used;
  for (long n = 0; n <= steps; n++) {
    long len = max(0L, end - p);
    if (len <= n_short) {
      near++;
      bool turn = false;
      for (size_t i = 0; i < turns.size() && !turn; i++) {
        const Turn &u = turns[i];
        if (u.st != s || u.h != t[p] || (long)u.near.size() != len) continue;
        turn = true;
        for (long j = 0; j < len && turn; j++) turn = t[p + 1 + j] == u.near[j] - '0';
        for (size_t j = 0; j < u.far.size() && turn; j++) turn = t[p - 1 - j] == u.far[j] - '0';
        if (turn) used.insert(i);
      }
      if (!turn) exits++, last = n;
    }
    int k = 2 * s + t[p];
    if (x[k] < 0) { printf("halts after %ld steps\n", n); return 0; }
    t[p] = w[k];
    if (w[k]) end = max(end, p);
    else if (p == end) while (end > 0 && !t[end] && end > p - size / 4) end--;
    p += d[k];
    s = x[k];
    if (p < 100 || p > size - 100) { printf("tape too small at step %ld\n", n); return 1; }
  }
  printf("%s: %ld steps, %ld of them near the end; %zu of %zu turns used; last other one at step %ld (%ld in all)\n",
         argv[1], steps, near, used.size(), turns.size(), last, exits);
}
