// One pass (A on the leftmost 1 -> A on the leftmost 1 again) from every tape of at most L cells that starts and
// ends with 1.  Let u be the word before the first 00 (the whole tape if there is none).  Claim checked: a pass
// halts only if u contains 1111, or starts with 111, or ends with 111.
// usage: g++ -O2 -o pass_check pass_check.cpp && ./pass_check 25
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;

int main(int argc, char** argv) {
  const string s = "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---";
  int L = argc > 1 ? atoi(argv[1]) : 20, W[6][2], M[6][2], X[6][2];
  for (int q = 0; q < 6; q++)
    for (int r = 0; r < 2; r++) {
      string t = s.substr(q * 7 + 3 * r, 3);
      X[q][r] = t[2] == '-' ? -1 : t[2] - 'A';
      W[q][r] = t[0] == '1';
      M[q][r] = t[1] == 'R' ? 1 : -1;
    }
  long long tapes = 0, halts = 0, good = 0, bad = 0, unfinished = 0;
  vector<int> T(4096);
  for (int len = 1; len <= L; len++)
    for (long long m = 0; m < (1LL << (len - 1)); m++) {
      string w = "1";
      for (int i = 0; i < len - 1; i++) w += char('0' + ((m >> i) & 1));
      if (w.back() == '0') continue;
      string u = w.substr(0, w.find("00"));
      bool risky = u.find("1111") != string::npos || u.substr(0, 3) == "111" ||
                   (u.size() >= 3 && u.substr(u.size() - 3) == "111");
      fill(T.begin(), T.end(), 0);
      int p = 2000, lo = p, q = 0, res = 0;
      for (int i = 0; i < len; i++) T[p + i] = w[i] - '0';
      for (long k = 0; k < 200000; k++) {
        if (k && q == 0 && T[p] == 1 && p <= lo + 10) {
          bool leftmost = true;
          for (int i = lo - 1; i < p; i++) leftmost &= !T[i];
          if (leftmost) { res = 1; break; }
        }
        int r = T[p];
        if (X[q][r] < 0) { res = 2; break; }
        T[p] = W[q][r];
        p += M[q][r];
        q = X[q][r];
        if (p < lo) lo = p;
      }
      tapes++;
      good += !risky;
      if (res == 0) unfinished++;
      if (res == 2) { halts++; bad += !risky; }
    }
  printf("tapes %lld, halt in the pass %lld, not risky %lld, not risky but halting %lld, unfinished %lld\n", tapes, halts,
         good, bad, unfinished);
  return bad || unfinished;
}
