// How often does the word that a halt needs (gen_needs_word.py) stand on the tape at the end visits of the run from blank tape?
// And if it is written into the tape there, at a random place, does the machine halt before it is back at the end?
// usage: word_run STEPS TRIALS < lines "MACHINE L|R STATE SYMBOL WORD"       (L: left end, R: right end)
#include <bits/stdc++.h>
using namespace std;
struct Rule { int write, move, state; };
Rule T[6][2];
int main(int argc, char **argv) {
  long steps = atof(argv[1]), trials = atof(argv[2]);
  string tm, word;
  char end, state;
  int symbol;
  while (cin >> tm >> end >> state >> symbol >> word) {
    for (int q = 0; q < 6; q++)
      for (int h = 0; h < 2; h++) {
        string r = tm.substr(7 * q + 3 * h, 3);   // tape stored from the end inward
        T[q][h] = r[0] == '-' ? Rule{-1, 0, 0} : Rule{r[0] - '0', (r[1] == end) ? -1 : 1, r[2] - 'A'};
      }
    const long N = 1L << 27, L = word.size();
    vector<char> t(N, 0);
    string w;
    for (char c : word) w += char(c - '0');
    long p = N / 2, lo = p, hi = p, visits = 0, with = 0, n = 0;
    int q = 0;
    vector<pair<long, vector<char>>> kept;                  // tapes at end visits, thinned out as the run goes on
    long every = 1;
    for (; n < steps; n++) {
      int h = t[p];
      if (p == lo && q == state - 'A' && h == symbol) {
        visits++;
        if (memmem(&t[p], hi - p + L + 1, w.data(), L)) with++;
        if (hi - p < 60000 && visits % every == 0) {
          kept.push_back({hi - p, vector<char>(t.begin() + p, t.begin() + hi + 1)});
          if (kept.size() > 200) {
            vector<pair<long, vector<char>>> half;
            for (size_t i = 0; i < kept.size(); i += 2) half.push_back(kept[i]);
            kept = half, every *= 2;
          }
        }
      }
      Rule &r = T[q][h];
      if (r.write < 0) { printf("halts\n"); return 0; }
      t[p] = r.write, p += r.move, q = r.state;
      lo = min(lo, p), hi = max(hi, p);
      if (p < 10 || p > N - 100) break;
    }
    mt19937_64 rng(1);
    long halts = 0, back = 0, open = 0;
    for (long i = 0; i < trials; i++) {
      auto &k = kept[rng() % kept.size()];
      if (k.first < 2 * L) continue;
      vector<char> s(400000, 0);
      long o = 150000, x = o, l = o, m = 0;
      copy(k.second.begin(), k.second.end(), s.begin() + o);
      copy(w.begin(), w.end(), s.begin() + o + 1 + rng() % (k.first - L));
      int a = state - 'A';
      for (; m < 20000000; m++) {
        if (m && x == l && a == state - 'A' && s[x] == symbol) { back++; break; }
        Rule &r = T[a][(int)s[x]];
        if (r.write < 0) { halts++; break; }
        s[x] = r.write, x += r.move, a = r.state, l = min(l, x);
        if (x < 10 || x > 399000) { m = 1L << 40; }
      }
      if (m >= 20000000) open++;
    }
    printf("%s %c%d at the %s end, %s: %.2e steps, %ld visits, %ld with the word; written in %zu tapes: %ld halts, %ld back, %ld open\n",
           tm.c_str(), state, symbol, end == 'L' ? "left" : "right", word.c_str(), (double)n, visits, with, kept.size(), halts, back, open);
    fflush(stdout);
  }
}
