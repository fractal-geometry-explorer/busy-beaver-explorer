// 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---, the machine table and nothing else, from the tape 0^inf 1 [B>] W 0^inf.
//   plainhalt MAXSTEPS < FILE     W is the first word in FILE (c/word2752.txt: the first cells of the word after round 2,752)
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
int main(int c, char **v) {
  const char *M = "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---";
  std::string W;
  std::cin >> W;
  std::vector<char> T(1 << 30, 0);
  size_t p = T.size() / 2;
  T[p - 1] = 1;
  for (size_t i = 0; i < W.size(); i++) T[p + i] = W[i] == '1';
  int s = 1;
  unsigned long long k = 0, max = c > 1 ? strtoull(v[1], 0, 10) : 1000000000;
  for (; k < max; k++) {
    const char *t = M + 7 * s + 3 * T[p];
    if (t[2] == '-') {
      printf("halts after %llu steps (the halting step included), state %c reading %d\n", k + 1, 'A' + s, T[p]);
      return 0;
    }
    T[p] = t[0] == '1';
    p += t[1] == 'R' ? 1 : -1;
    s = t[2] - 'A';
    if (p < 1 || p + 1 >= T.size()) return 1;
  }
  printf("no halt in %llu steps\n", k);
}
