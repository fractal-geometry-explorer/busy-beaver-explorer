// returns.cpp : does the run of X(0, M, b) come back to an earlier form with other counts?
//
//   g++ -O2 -o returns returns.cpp && ./returns B STEPS [ARRIVAL]
//
// The moves are those of lean/Sym.lean with numbers instead of symbolic counts: a side is a list of cells and of
// blocks of n tokens t_(3j+2), and a block is crossed in one move.  At every arrival at the left end the whole tape is
// cut where two equal cells meet; the pieces, with equal neighbours joined into runs, do not depend on how the blocks
// are written.  Two arrivals have the same form if state and list of runs agree when the lengths of the runs are
// ignored.  Printed, each time the step count has grown by 2.5: the fewest runs of any tape since the last line and
// where it was, and the forms seen before.  At the end: the longest wait, in arrivals, between two visits of a form.
// With ARRIVAL only the runs of that tape are printed, as "length of the piece, cell at the cut (2: the last), pieces".
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <istream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long ll;

enum { T = 2, W = 3, V = 4 };       // forms of a block; 0 and 1 are single cells
struct Item { int form, j; ll n; };
struct Run { int len, cut; ll n; };
typedef vector<Item> Side;          // nearest item last

const char *TABLE = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";
int wr[6][2], right_[6][2], to[6][2];
Side l, r;
int q = 0;
bool facing_left = false;
ll steps = 0;

void read_table() {
  for (int i = 0; i < 6; i++) for (int a = 0; a < 2; a++) {
    const char *p = TABLE + 7 * i + 3 * a;
    to[i][a] = *p == '-' ? -1 : p[2] - 'A';
    wr[i][a] = p[0] - '0'; right_[i][a] = p[1] == 'R';
  }
}
void push(Side &s, int form, int j, ll n) {
  if (n == 0) return;
  if (form > 1 && !s.empty() && s.back().form == form && s.back().j == j) s.back().n += n;
  else s.push_back({form, j, n});
}
void cell(Side &s, int c) { s.push_back({c, 0, 1}); }

// the cells of one token, nearest first
vector<int> word(int form, int j) {
  vector<int> w;
  if (form == T) { for (int i = 0; i < 3 * j + 2; i++) w.insert(w.end(), {0, 1}); w.push_back(0); }
  if (form == W) { for (int i = 0; i < 3 * j + 1; i++) w.insert(w.end(), {1, 0}); w.insert(w.end(), {0, 1, 0}); }
  if (form == V) { w = {1, 1, 1, 1, 0}; for (int i = 0; i < 3 * j; i++) w.insert(w.end(), {1, 0}); }
  return w;
}
void unroll(Side &s, Item x) {
  push(s, x.form, x.j, x.n - 1);
  vector<int> w = word(x.form, x.j);
  for (size_t i = w.size(); i-- > 0;) cell(s, w[i]);
}
// j if the right side starts with a spelled token t_(3j+2), else -1
int parse(size_t &left) {
  int i = (int)r.size() - 1, k = 0;
  while (i >= 1 && r[i].form == 0 && r[i - 1].form == 1) k++, i -= 2;
  if (k % 3 != 2 || i < 0 || r[i].form != 0) return -1;
  left = i;
  return (k - 2) / 3;
}

bool move() {
  if (facing_left) {
    Item x = {0, 0, 1};
    if (!l.empty()) { x = l.back(); l.pop_back(); }
    if (x.form < 2) { r.push_back(x); facing_left = false; }
    else if (q == 0) { push(r, W, x.j, x.n); steps += x.n * (6 * x.j + 5); }
    else unroll(l, x);
    return true;
  }
  size_t n = l.size(), m = r.size();
  bool ready = q == 0 && n >= 3 && l[n - 1].form == 1 && l[n - 2].form == 1 && l[n - 3].form == 0;
  auto cross = [&](int j, ll k) {
    l.resize(n - 3);
    push(l, V, j, k);
    cell(l, 0); cell(l, 1); cell(l, 1);
    steps += k * (32 * j + 5);
  };
  int c = m ? r.back().form : 0;
  if (c > 1) {
    Item x = r.back();
    r.pop_back();
    if (ready && c == T) cross(x.j, x.n); else unroll(r, x);
    return true;
  }
  if (m > 3 && c == 0 && r[m - 2].form == 1 && r[m - 3].form == 0 && r[m - 4].form == W) {
    Item x = r[m - 4];
    r.resize(m - 4);
    cell(r, 0); cell(r, 1); cell(r, 0);
    push(r, T, x.j, x.n);
    return true;
  }
  size_t left;
  int j = ready && m && c == 0 ? parse(left) : -1;
  if (j >= 0) { r.resize(left); cross(j, 1); return true; }
  if (m) r.pop_back();
  if (to[q][c] < 0) return false;
  steps++;
  int w = wr[q][c];
  if (right_[q][c]) cell(l, w); else { cell(r, w); facing_left = true; }
  q = to[q][c];
  return true;
}

// a block among the last k items of the left side: the head is not at the left end
bool block_near(size_t k) {
  for (size_t i = l.size() > k ? l.size() - k : 0; i < l.size(); i++) if (l[i].form > 1) return true;
  return false;
}

// after a move: is this an arrival at the left end?  `away`: the head has left the end since the last one
bool arrival(bool &away) {
  if (!away) { away = l.size() > 14 || block_near(15); return false; }
  if (l.size() >= 6 || block_near(6)) return false;
  away = false;
  return true;
}

// the tape as runs of equal pieces; l holds cells only here
vector<Run> pieces() {
  vector<Run> out;
  int last = -1, len = 0;
  auto add = [&](int length, int cut, ll n) {
    if (!out.empty() && out.back().len == length && out.back().cut == cut) out.back().n += n;
    else out.push_back({length, cut, n});
  };
  auto put = [&](int c) {
    if (c == last) { add(len, c, 1); len = 0; }
    last = c; len++;
  };
  for (Item &x : l) put(x.form);
  for (size_t i = r.size(); i-- > 0;) {
    Item x = r[i];
    if (x.form < 2) { put(x.form); continue; }
    vector<int> w = word(x.form, x.j);
    ll spelled = x.form == V ? x.n : min(x.n, 2LL);    // each further T or W is one more piece 0101..0
    for (ll k = 0; k < spelled; k++) for (int c : w) put(c);
    if (x.n > spelled) add(6 * x.j + 5, 0, x.n - spelled);
  }
  add(len, 2, 1);
  return out;
}

// put the tape "length:cut:pieces ..." read from `in` under the head, which turns left over the first cells `left`
vector<Run> load(istream &in, const string &left) {
  vector<int> cells;
  vector<Run> t;
  int c = left[0] - '0', len, cut;
  ll n;
  char colon;
  while (in >> len >> colon >> cut >> colon >> n) {
    t.push_back({len, cut, n});
    for (ll k = 0; k < n; k++) {
      for (int i = 0; i < len; i++) { cells.push_back(c); c ^= 1; }
      c ^= 1;
    }
  }
  l.clear(); r.clear();
  for (size_t i = 0; i < left.size(); i++) cell(l, cells[i]);
  for (size_t i = cells.size(); i-- > left.size();) cell(r, cells[i]);
  steps = 0;
  facing_left = true;
  return t;
}

// the runs from..to of a tape as load() reads them
string text(const vector<Run> &t, size_t from, size_t to) {
  string out;
  for (size_t i = from; i < to; i++) out += to_string(t[i].len) + ':' + to_string(t[i].cut) + ':' + to_string(t[i].n) + ' ';
  return out;
}

// the tape X(0, M, b)
void start(ll b) {
  for (const char *p = "10111110111110101010101010111011"; *p; p++) cell(l, *p - '0');
  push(r, T, 0, 1); push(r, T, 1, b); push(r, T, 0, 3); push(r, T, 2, 1); push(r, T, 0, 6);
}

#ifndef NO_MAIN
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: returns B STEPS [ARRIVAL]\n"); return 1; }
  ll b = atoll(argv[1]), show = argc > 3 ? atoll(argv[3]) : 0;
  double limit = atof(argv[2]), next = 1e6;
  read_table();
  start(b);

  unordered_map<uint64_t, ll> last;           // form -> its last arrival
  ll arrivals = 0, seen = 0, wait = 0, fewest = 0, at = 0;
  bool away = true;
  while (steps < limit) {
    if (!move()) { printf("HALT after %lld steps\n", steps); return 0; }
    if (!arrival(away)) continue;
    arrivals++;
    if (arrivals < show) continue;
    vector<Run> tape = pieces();
    if (arrivals == show) { for (Run &x : tape) printf("%d %d %lld\n", x.len, x.cut, x.n); return 0; }
    uint64_t h = q * 2 + facing_left + 1;
    for (Run &x : tape) { h = (h ^ (uint64_t)(4 * x.len + x.cut)) * 1099511628211ULL; h ^= h >> 29; }
    auto it = last.find(h);
    if (it != last.end()) { seen++; wait = max(wait, arrivals - it->second); }
    last[h] = arrivals;
    if (!fewest || (ll)tape.size() < fewest) fewest = tape.size(), at = arrivals;
    if (!show && steps > next) {
      printf("to step %.3g: %lld arrivals, fewest runs %lld (arrival %lld), forms seen before %lld\n",
             (double)steps, arrivals, fewest, at, seen);
      fflush(stdout);
      fewest = 0;
      while (steps > next) next *= 2.5;
    }
  }
  printf("b = %lld, %.3g steps, %lld arrivals: forms seen before %lld, longest wait %lld arrivals\n", b,
         (double)steps, arrivals, seen, wait);
}
#endif
