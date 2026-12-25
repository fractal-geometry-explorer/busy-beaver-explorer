// 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: how much of the left end repeats.
// At the start of each round (12 new cells at the left end) compares the first 8,000 cells with those of P = 1, 2, 4 ..
// 512 rounds earlier and prints the smallest agreement since the last line.
//   g++ -O2 -std=c++17 leftend_order.cpp -o leftend_order && ./leftend_order 8e9 (steps, about 45 s)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
typedef string S;
int wr[12] = {1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1}, mv[12] = {1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1},
    nx[12] = {1, 1, 2, 4, 3, 5, -1, 1, 0, 2, 1, 0};
static unsigned char z[1 << 21];
int main(int c, char** v) {
  long T = atof(v[1]);
  const int L = 8000, B = 1024;
  vector<S> H(B);
  int h = 1 << 20, s = 0, lo = h, hi = h, mx = 0;
  long lk = 0, le = 0;
  long ne = 0;
  int Ps[] = {1, 2, 4, 8, 16, 32, 64, 128, 256, 512};
  long nxt = 16;
  double dep = 0;
  int cnt = 0;
  vector<int> mins(10, 1 << 30);
  for (long k = 0; k < T; k++) {
    int i = s * 2 + z[h];
    z[h] = wr[i];
    h += mv[i];
    s = nx[i];
    if (h > hi) hi = h;
    if (h - lo > mx) mx = h - lo;
    if (h < lo) {
      lo = h;
      if (s == 1 && k - lk == 3) {
        bool lng = k - le > 172;
        le = k;
        if (lng) {
          ne++;
          S x((char*)z + lo, L);
          dep += mx;
          cnt++;
          mx = 0;
          for (int a = 0; a < 10; a++)
            if (ne > Ps[a]) {
              auto& y = H[(ne - Ps[a]) % B];
              int j = 0;
              while (j < L && x[j] == y[j]) j++;
              mins[a] = min(mins[a], j);
            }
          H[ne % B] = x;
          if (ne >= nxt) {
            printf("ep %ld step %.3g left %d width %d mean depth %.0f | min agreement since last line, P=1,2,4..512:",
                   ne, (double)k, (1 << 20) - lo, hi - lo, dep / cnt);
            for (int a = 0; a < 10; a++) printf(" %d", mins[a] == 1 << 30 ? -1 : mins[a]);
            puts("");
            mins.assign(10, 1 << 30);
            dep = 0;
            cnt = 0;
            nxt = nxt * 1.5;
          }
        }
      }
      lk = k;
    }
  }
}
