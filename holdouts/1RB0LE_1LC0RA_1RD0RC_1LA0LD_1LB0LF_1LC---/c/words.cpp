// The words that the unread side offers at the forks of the run (lean/Fork.lean, lean/Both.lean), and how each fork is reached.
// A fork: state C, 1110 from the head's cell on, 110 before the head; the word is what follows the 1110.
// Start state 0: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---; 4: its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---.
// g++ -O2 -o words words.cpp && ./words START STEPS LENGTH
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
static const int N = 1 << 20;
static unsigned char t[N];
int main(int c, char **v) {
  const char *m = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
  int nx[12], wr[12], mv[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]), h = N / 2, len = atoi(v[3]), last = -1;
  long steps = atof(v[2]), small = 0, sweep = 0, dirty = 0;
  std::map<std::string, long> words;
  for (long k = 0; k < steps; k++) {
    const unsigned char *p = t + h;
    if (s == 2 && p[1] && p[2] && !p[3]) {                 // the marks k (head reads 0) and K (head reads 1)
      if (p[0] && !p[-1] && p[-2] && p[-3]) {
        std::string w;
        for (int j = 4; j < 4 + len; j++) w += char('0' + p[j]);
        words[w]++;
        (last == h ? small : sweep)++;                     // from the mark k on the same cell, or after a longer way out
        for (int j = 1; j < 60; j++) if (p[j + 2] && ((p[j] && p[j + 1]) || (!p[j] && !p[j + 1] && p[j + 3]))) { dirty++; break; }
      }
      last = p[0] ? -1 : h;
    }
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("halt after %ld steps\n", k); return 0; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h < 80 || h > N - 80) { printf("tape too short\n"); return 1; }
  }
  for (auto &x : words) printf("%s %ld\n", x.first.c_str(), x.second);
  printf("%zu words; reached by the short move %ld, by a longer one %ld; not clean %ld\n", words.size(), small, sweep, dirty);
}
