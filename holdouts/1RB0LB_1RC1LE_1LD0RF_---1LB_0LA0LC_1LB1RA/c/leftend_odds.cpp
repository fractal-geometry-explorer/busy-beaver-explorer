// 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: how often does it halt when only the first D cells at the left end are
// real? Beyond them the tape is random (fair bits, never 000). Counts halts within the next G six-cell extensions of
// the left end.
//   g++ -O2 -std=c++17 leftend_odds.cpp -o leftend_odds && ./leftend_odds 40 20 60          (D, G, seconds)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <random>
#include <unordered_set>
#include <ctime>
using namespace std;
typedef string S;
int wr[12] = {1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1}, mv[12] = {1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1},
    nx[12] = {1, 1, 2, 4, 3, 5, -1, 1, 0, 2, 1, 0};
static unsigned char z[1 << 18];
static char t[1 << 16];
const int O = 1 << 15;
int main(int c, char** v) {
  int D = atoi(v[1]), G = atoi(v[2]);
  double TL = atof(v[3]);
  mt19937_64 r(D);
  vector<S> W;
  {
    int h = 1 << 17, s = 0, lo = h;
    long lk = 0, ne = 0;
    unordered_set<S> sn;
    for (long k = 0; k < 6000000; k++) {
      int i = s * 2 + z[h];
      z[h] = wr[i];
      h += mv[i];
      s = nx[i];
      if (h < lo) {
        lo = h;
        if (s == 1 && k - lk == 3 && ++ne > 400) {
          S y((char*)z + lo, D);
          if (sn.insert(y).second) W.push_back(y);
        }
        lk = k;
      }
    }
  }
  long n = 0, H = 0, un = 0;
  clock_t c0 = clock();
  vector<long> at(G + 1);
  while (double(clock() - c0) / CLOCKS_PER_SEC < TL) {
    n++;
    memset(t + O - 600, 0, 600);
    memcpy(t + O, W[r() % W.size()].data(), D);
    int e = O + D, h = O, lo = O, s = 1, g = 0;
    long lk = 0;
    for (long k = 1;; k++) {
      if (k > 200000) {
        un++;
        break;
      }
      if (h == e) {
        if (e - O > 1500) {
          un++;
          break;
        }
        int b = r() & 1;
        if (!b && !t[e - 1] && !t[e - 2]) b = 1;
        t[e++] = b;
      }
      int i = s * 2 + t[h];
      if (nx[i] < 0) {
        H++;
        at[g]++;
        break;
      }
      t[h] = wr[i];
      h += mv[i];
      s = nx[i];
      if (h < lo) {
        if (lo < O - 550) break;
        lo = h;
        t[h] = 0;
        if (s == 1 && k - lk == 3 && ++g >= G) break;
        lk = k;
      }
    }
  }
  printf("D=%d words %zu trials %ld halts %ld rate %.2e unfinished %ld; round of the halt:", D, W.size(), n, H,
         (double)H / n, un);
  for (int a = 0; a < G; a++) printf(" %ld", at[a]);
  puts("");
}
