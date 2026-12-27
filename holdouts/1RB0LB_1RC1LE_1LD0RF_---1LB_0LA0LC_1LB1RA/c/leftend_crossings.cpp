// 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: crossings of a cut K cells from the left end, between two extensions of
// that end. Upper case: head goes right over the cut in that state; lower case: it comes back. Prints how many
// different crossing sequences occur for each K and when the last new one appeared.
//   g++ -O2 -std=c++17 leftend_crossings.cpp -o leftend_crossings && ./leftend_crossings 6e9 (steps, about 30 s)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <map>
#include <vector>
using namespace std;
typedef string S;
int wr[12] = {1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1}, mv[12] = {1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1},
    nx[12] = {1, 1, 2, 4, 3, 5, -1, 1, 0, 2, 1, 0};
static unsigned char t[1 << 21];
int main(int c, char** v) {
  long T = atof(v[1]);
  vector<int> Ks = {28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80, 96, 128, 192};
  int nk = Ks.size();
  vector<S> cur(nk);
  vector<map<S, pair<long, long>>> M(nk);
  int h = 1 << 20, s = 0, lo = h, ep = 0;
  long lk = 0, ne = 0;
  vector<vector<size_t>> hist(nk);
  long nxt = 64;
  for (long k = 0; k < T; k++) {
    int i = s * 2 + t[h];
    t[h] = wr[i];
    int o = h;
    h += mv[i];
    s = nx[i];
    if (ep) {
      int d = o - ep;
      if (d >= 27 && d <= 192)
        for (int a = 0; a < nk; a++) {
          if (mv[i] > 0 && d == Ks[a] - 1) {
            cur[a] += char('A' + s);
          } else if (mv[i] < 0 && d == Ks[a])
            cur[a] += char('a' + s);
        }
    }
    if (h < lo) {
      lo = h;
      if (s == 1 && k - lk == 3) {
        ne++;
        if (ep)
          for (int a = 0; a < nk; a++)
            if (cur[a].size()) {
              auto& p = M[a][cur[a]];
              if (!p.first) p.second = ne;
              p.first++;
            }
        ep = lo;
        for (auto& x : cur) x = "";
        if (ne == nxt) {
          for (int a = 0; a < nk; a++) hist[a].push_back(M[a].size());
          nxt *= 2;
        }
      }
      lk = k;
    }
  }
  printf("episodes %ld\n", ne);
  for (int a = 0; a < nk; a++) {
    printf("K=%d distinct traces at 64,128,..:", Ks[a]);
    for (auto x : hist[a]) printf(" %zu", x);
    printf(" end %zu", M[a].size());
    long last = 0;
    size_t ml = 0;
    for (auto& x : M[a]) {
      last = max(last, x.second.second);
      ml = max(ml, x.first.size());
    }
    printf(" last new at %ld maxlen %zu\n", last, ml);
    if (a < 6 || c > 2)
      for (auto& x : M[a])
        if (M[a].size() < 20) printf("     %ld (first %ld) %s\n", x.second.first, x.second.second, x.first.c_str());
  }
}
