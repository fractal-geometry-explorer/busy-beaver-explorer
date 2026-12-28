// All words that the three moves of lean/TailMoves.lean make from the word 01 without going past L cells: does the third move halt on one of them?
//   1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC
// moves on a word x (the tape right of the head, blank behind it):  x -> 1x,  x -> 01x,  x -> what the head leaves when it runs into x from 1 1.
// g++ -O2 -o three_moves three_moves.cpp && ./three_moves L        (L = 34: 31,518,215 words, 24 s, 4.5 GB)
// A word longer than L is dropped, so "no halt" says nothing about words that are made only through longer ones.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using u64 = uint64_t;
static const char *TM = "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC";
static int W[6][2], D[6][2], Q[6][2], L;

// a word is a number: a leading 1, then its cells from left to right; 0 stands for a halt, 1 for a result that is too long
static u64 bounce(u64 id) {
  unsigned char t[256] = {1, 1};
  int n = 63 - __builtin_clzll(id), p = 2, q = 4;
  for (int i = 0; i < n; i++) t[2 + i] = id >> (n - 1 - i) & 1;
  while (p >= 0) {
    if (p > 200) return 1;
    int b = t[p];
    if (q == 5 && !b) return 0;
    t[p] = W[q][b]; p += D[q][b]; q = Q[q][b];
  }
  if (q != 3) { puts("left in another state"); exit(1); }
  int m = 200;
  while (m > 0 && !t[m - 1]) m--;
  if (m > L) return 1;
  u64 r = 1;
  for (int i = 0; i < m; i++) r = r << 1 | t[i];
  return r;
}

int main(int argc, char **argv) {
  L = argc > 1 ? atoi(argv[1]) : 27;
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = TM + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] - 'A';
  }
  std::vector<bool> seen((size_t)2 << L);
  std::vector<u64> todo;
  auto add = [&](u64 x) { if (!seen[x]) { seen[x] = true; todo.push_back(x); } };
  add(0b101);
  size_t words = 0;
  while (!todo.empty()) {
    u64 x = todo.back(); todo.pop_back(); words++;
    int n = 63 - __builtin_clzll(x);
    u64 cells = x ^ (u64)1 << n;
    if (n + 1 <= L) add((u64)1 << (n + 1) | (u64)1 << n | cells);
    if (n + 2 <= L) add((u64)1 << (n + 2) | (u64)1 << n | cells);
    u64 y = bounce(x);
    if (!y) {
      printf("halt on ");
      for (int i = n - 1; i >= 0; i--) putchar('0' + (x >> i & 1));
      puts("");
      return 1;
    }
    if (y > 1) add(y);
  }
  printf("%zu words of at most %d cells, no halt\n", words, L);
}
