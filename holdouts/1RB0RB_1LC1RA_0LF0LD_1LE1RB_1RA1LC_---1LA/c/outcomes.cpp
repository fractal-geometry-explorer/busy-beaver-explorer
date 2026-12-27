// How the round that starts from the word  u (1 0)^k 2 1 0  with leftmost block 1^a ends, for k = 0, 1, ..., KMAX.
//
//   outcomes U A KMAX BUDGET      U: digits 0-9, A >= 2 even.  Prints one letter per k: H halt, R left record, ? out of budget.
//
// The left side of the tape is read in pairs of cells, nearest pair first: (0, 1^2d) is d pairs "1" and then a pair "0".  Three moves
// a, c, d act on the pairs (README, "Three moves"): the first pair changes, and a list of moves goes on to the pair behind it.
//   a:  0 -> 1,        1 -> 0
//   d:  0 -> 0, c      1 -> 1
//   c:  0 -> 1, a      1 -> 0, d c
// The rows of 2s at the right end send the stream c a d c d c a, c a d c d c a, ... into u (1 0)^k.  At the left end x is
// the rest of the leftmost block: a flips x, d at x = 0 adds a pair 0, c at x = 0 halts and c at x = 1 is a left record.
//
// build: g++ -O2 -std=c++17 -o outcomes outcomes.cpp
#include <cstdio>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>
using namespace std;

enum { A, C, D };

// Applies move m to pair p; the moves for the pair behind it are appended to out.
static void act(int &p, int m, vector<int> &out) {
  if (m == A) p ^= 1;
  else if (m == D) { if (!p) out.push_back(C); }
  else if (!p) { p = 1; out.push_back(A); }
  else { p = 0; out.push_back(D); out.push_back(C); }
}

static char round_end(const string &u, int a, int k, double budget) {
  vector<int> far;                                         // the pairs of u and of the leftmost block, nearest first
  for (size_t i = u.size(); i--;) {
    for (int j = 0; j < u[i] - '0'; j++) far.push_back(1);
    far.push_back(0);
  }
  for (; a - 1 >= 2; a -= 2) far.push_back(1);
  int x = a - 1;

  vector<int> near;                                        // (1 0)^k: the pairs 0 1 0, k times
  for (int i = 0; i < k; i++) near.insert(near.end(), {0, 1, 0});
  static const int stream[] = {C, A, D, C, D, C, A};
  vector<pair<int, size_t>> todo;
  vector<int> next;
  double moves = 0;
  for (size_t t = 0; moves < budget; t++) {
    todo.push_back({stream[t % 7], 0});
    while (!todo.empty()) {
      auto [m, i] = todo.back();
      todo.pop_back();
      moves++;
      if (i < near.size() + far.size()) {
        next.clear();
        act(i < near.size() ? near[i] : far[i - near.size()], m, next);
        for (size_t j = next.size(); j--;) todo.push_back({next[j], i + 1});
      } else if (m == A) x ^= 1;
      else if (m == C) return x ? 'R' : 'H';
      else if (!x) far.push_back(0);
    }
  }
  return '?';
}

int main(int c, char **v) {
  if (c != 5) { puts("outcomes U A KMAX BUDGET"); return 2; }
  string ends;
  for (int k = 0; k <= atoi(v[3]) && (ends.empty() || ends.back() != '?'); k++) ends += round_end(v[1], atoi(v[2]), k, atof(v[4]));
  puts(ends.c_str());
}
