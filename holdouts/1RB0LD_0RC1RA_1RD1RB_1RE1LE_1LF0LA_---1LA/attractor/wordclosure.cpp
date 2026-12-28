// Closed-set search that forgets whole words instead of cells far from the head.
//
// Each side of the tape is summed up by a short string, nearest cell last. When its end reads as a list of at least K
// words, or as words behind an earlier star, the words become a star, which stands for any tape seen to lead there.
// What lies beyond the star is dropped, only the last C cells are kept, and a run of 11 ones counts as a run of 8.
//
// ./wordclosure closure CL KL CR KR LIMIT   the smallest set that holds the blank tape and is closed under a step;
//                                           prints halt, closed, or limit (more than LIMIT situations)
// ./wordclosure real CL KL CR KR STEPS      the situations that the runs of Z, X and Y use in STEPS steps each
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

static const char *TABLE[6] = {"1RB0LD", "0RC1RA", "1RD1RB", "1RE1LE", "1LF0LA", "---1LA"};
static int WRITE[6][2], RIGHT[6][2], NEXT[6][2];

static bool ends(const string &a, const string &b) {
  return a.size() >= b.size() && !a.compare(a.size() - b.size(), b.size(), b);
}

struct Side {
  struct Word { string word, ahead; };  // `ahead`: cells that must follow before the word counts as complete
  vector<Word> words;
  int keep, need;
  unordered_map<string, int> ids;
  vector<string> text;
  vector<array<int, 2>> after;
  vector<vector<pair<int, int>>> before;   // (side, cell) pairs seen to lead to this side
  vector<vector<pair<int, int>>> waiting;  // (other side, state) pairs that ask for the nearest cell of this side

  Side(vector<Word> w, int c, int k) : words(move(w)), keep(c), need(k) { id("^"); }
  int id(const string &x) {
    auto r = ids.insert({x, (int)text.size()});
    if (r.second) { text.push_back(x); after.push_back({-1, -1}); before.push_back({}); waiting.push_back({}); }
    return r.first->second;
  }
  int push(int side, int cell) {
    if (after[side][cell] < 0) { int r = id(shorten(text[side], cell)); after[side][cell] = r; }
    return after[side][cell];
  }
  string shorten(string x, int cell) const {
    if (x == "^" && cell == 0) return x;
    x += char('0' + cell);
    if (ends(x, "11111111111")) x.resize(x.size() - 3);
    for (auto &w : words) {
      if (!ends(x, w.word + w.ahead)) continue;
      string rest = x.substr(0, x.size() - w.ahead.size());
      int count = 0;
      for (bool more = true; more && ends(rest, "*") == false;) {
        more = false;
        for (auto &v : words)
          if (ends(rest, v.word)) { rest.resize(rest.size() - v.word.size()); count++; more = true; break; }
      }
      bool star = ends(rest, "*");
      if (star || count >= need) { x = rest + (star ? "" : "*") + w.ahead; break; }
    }
    size_t last = x.rfind('*');
    if (last != string::npos && last > 0) {
      size_t earlier = x.rfind('*', last - 1);
      if (earlier != string::npos) x = x.substr(earlier + 1);
    }
    return (int)x.size() > keep ? x.substr(x.size() - keep) : x;
  }
};

static Side left_side(int c, int k) {
  vector<Side::Word> w;
  for (int n = 9; n >= 1; n--) w.push_back({string(n, '1') + "0", ""});
  return Side(w, c, k);
}
static Side right_side(int c, int k) {  // written from far to near, so 11111110 reads 01111111
  return Side({{"01111111", "0"}, {"011111", "0"}, {"0111", "0"}, {"010", "011"}, {"01010", ""}, {"0100", "01"}, {"011", "01"}}, c, k);
}
static uint64_t code(int l, int s, int c, int r) { return (uint64_t)l << 34 | (uint64_t)r << 4 | s << 1 | c; }

static void closure(Side &L, Side &R, size_t limit) {
  unordered_set<uint64_t> seen, asked_left, asked_right;
  vector<uint64_t> todo;
  set<array<int, 3>> left_edges, right_edges;
  auto add = [&](int l, int s, int c, int r) { if (seen.insert(code(l, s, c, r)).second) todo.push_back(code(l, s, c, r)); };
  L.before[0].push_back({0, 0}); left_edges.insert({0, 0, 0});
  R.before[0].push_back({0, 0}); right_edges.insert({0, 0, 0});
  add(0, 0, 0, 0);
  const char *result = "closed";
  for (size_t i = 0; i < todo.size(); i++) {
    int c = todo[i] & 1, s = todo[i] >> 1 & 7, r = todo[i] >> 4 & 0x3fffffff, l = todo[i] >> 34, t = NEXT[s][c], b = WRITE[s][c];
    if (t < 0) {
      result = "halt";
      printf("first halt: %s [%c%d] %s\n", L.text[l].c_str(), 'A' + s, c, string(R.text[r].rbegin(), R.text[r].rend()).c_str());
      break;
    }
    if (RIGHT[s][c]) {
      int l2 = L.push(l, b);
      if (left_edges.insert({l, b, l2}).second) {
        L.before[l2].push_back({l, b});
        for (size_t j = 0; j < L.waiting[l2].size(); j++) { auto w = L.waiting[l2][j]; add(l, w.second, b, w.first); }
      }
      if (asked_right.insert((uint64_t)r << 32 | (uint64_t)l2 << 3 | t).second) {
        R.waiting[r].push_back({l2, t});
        for (auto &e : R.before[r]) add(l2, t, e.second, e.first);
      }
    } else {
      int r2 = R.push(r, b);
      if (right_edges.insert({r, b, r2}).second) {
        R.before[r2].push_back({r, b});
        for (size_t j = 0; j < R.waiting[r2].size(); j++) { auto w = R.waiting[r2][j]; add(w.first, w.second, b, r); }
      }
      if (asked_left.insert((uint64_t)l << 32 | (uint64_t)r2 << 3 | t).second) {
        L.waiting[l].push_back({r2, t});
        for (auto &e : L.before[l]) add(e.first, t, e.second, r2);
      }
    }
    if (todo.size() > limit) { result = "limit"; break; }
  }
  printf("%s: situations %zu, left sides %zu, right sides %zu\n", result, todo.size(), L.text.size(), R.text.size());
}

static void real(Side &L, Side &R, long steps) {
  const long origin = 1L << 21;
  unordered_set<uint64_t> all;
  for (int start : {0, 2, 3}) {
    vector<int> left(2 * origin, 0), right(2 * origin, 0);  // summary of the cells left (right) of each cell
    vector<unsigned char> tape(2 * origin);
    unordered_set<uint64_t> seen;
    uint64_t last = ~0ull;
    long h = origin;
    int s = start;
    for (long i = 0; i < steps; i++) {
      int c = tape[h], t = NEXT[s][c];
      uint64_t k = code(left[h], s, c, right[h]);
      if (k != last) seen.insert(last = k);
      if (t < 0) { printf("halt at step %ld\n", i); break; }
      tape[h] = WRITE[s][c];
      if (RIGHT[s][c]) { int x = L.push(left[h], tape[h]); left[++h] = x; }
      else { int x = R.push(right[h], tape[h]); right[--h] = x; }
      s = t;
    }
    all.insert(seen.begin(), seen.end());
    printf("start %c: situations %zu, all starts so far %zu, left sides %zu, right sides %zu\n", 'A' + start, seen.size(), all.size(),
           L.text.size(), R.text.size());
  }
}

int main(int argc, char **argv) {
  if (argc != 7) return fprintf(stderr, "usage: wordclosure closure|real CL KL CR KR LIMIT|STEPS\n"), 2;
  for (int q = 0; q < 6; q++)
    for (int c = 0; c < 2; c++) {
      const char *t = TABLE[q] + 3 * c;
      WRITE[q][c] = t[0] == '1'; RIGHT[q][c] = t[1] == 'R'; NEXT[q][c] = t[0] == '-' ? -1 : t[2] - 'A';
    }
  Side L = left_side(atoi(argv[2]), atoi(argv[3])), R = right_side(atoi(argv[4]), atoi(argv[5]));
  if (!strcmp(argv[1], "real")) real(L, R, (long)atof(argv[6]));
  else closure(L, R, (size_t)atof(argv[6]));
}
