// 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: random clean lists, with the last block forced to run out at chosen
// moments (mostly near the last place; the list starts just after the first one).  Counts how many are needed before
// the defect is 0 1111 00. usage: coincidences SEED SECONDS
#include <bits/stdc++.h>
using namespace std;
typedef string str;
static const char* TM = "1RB0LE1RC0LB1RD1RF1RE0RB1LA0RD0RE---";
static bool sw(str& x, bool& h) {
  static char t[9000];
  if (x.size() > 4000) return false;
  memset(t, 0, 9000);
  int p = 6000, q = 4, st = 6000 - 1 - (int)x.size(), hi = p;
  t[p - 1] = 1;
  for (size_t i = 0; i < x.size(); i++) t[st + i] = x[i] - '0';
  for (;;) {
    const char* a = TM + 6 * q + 3 * t[p];
    if (a[0] == '-') {
      h = true;
      return false;
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    if (p <= st + 1 || p > 8990) return false;
    if (p > hi) {
      hi = p;
      if (q == 4 && t[p - 1]) {
        x.clear();
        for (int i = st; i < p - 1; i++) x += char('0' + t[i]);
        return true;
      }
    }
  }
}
static size_t defect(const str& x) {
  size_t n = x.size();
  for (;;) {
    while (n >= 2 && x[n - 2] == '1' && x[n - 1] == '0') n -= 2;
    if (n >= 5 && x.compare(n - 5, 5, "01100") == 0)
      n -= 5;
    else
      return n;
  }
}
int main(int c, char** v) {
  srand48(atoi(v[1]));
  double sec = atof(v[2]);
  clock_t t0 = clock();
  map<int, long> hit, run;
  map<int, str> ex;
  long n = 0;
  while ((clock() - t0) / (double)CLOCKS_PER_SEC < sec) {
    n++;
    int K = 2 + lrand48() % 4, B = 2 + lrand48() % 4;
    str s = "10101010101010101010101010101010101010101010101010101010101010101010", h;
    for (int i = 0; i < K; i++) {
      int b = 1 + lrand48() % B;
      h += to_string(b) + " ";
      s += "01100";
      for (int j = 0; j < b; j++) s += "10";
    }
    s += "01100";
    for (int j = lrand48() % 4; j--;) s += "10";
    long prev = -1;
    str cur = s + "011";
    for (int d = 1; d < 9; d++) {
      run[d]++;
      vector<str> st;
      vector<int> near;
      bool hal = false;
      str how;
      for (int t = 0; t < 400; t++) {
        size_t e = defect(cur);
        if (e < 24) break;
        if (cur.compare(e - 6, 6, "111100") == 0 && cur[e - 7] == '0') {
          hal = true;
          how = " defect " + cur.substr(e > 34 ? e - 34 : 0, 34);
          break;
        }
        // a payer of the zone: the last block, if there is a separator before it
        size_t k = cur.size();
        while (k >= 2 && cur[k - 2] == '1' && cur[k - 1] == '0') k -= 2;
        if (k >= 5 && k > e && cur.compare(k - 5, 5, "01100") == 0) {
          st.push_back(cur.substr(0, k - 5));
          if (prev >= 0 && labs((long)e - prev) <= 14) near.push_back(st.size() - 1);
          cur = cur.substr(0, k) + str(80, '1');
          for (size_t i = k + 1; i < cur.size(); i += 2) cur[i] = '0';
        }
        bool ha = false;
        if (!sw(cur, ha)) {
          if (ha) {
            hal = true;
            how = " halt " + cur.substr(e > 34 ? e - 34 : 0, 34);
          }
          break;
        }
      }
      if (hal) {
        hit[d]++;
        if (!ex.count(d)) {
          ex[d] = h + how;
          printf("after %d run-outs: list %s\n", d, ex[d].c_str());
          fflush(stdout);
        }
        break;
      }
      if (st.empty()) break;
      int k = near.size() && drand48() < .8 ? near[lrand48() % near.size()] : lrand48() % st.size();
      prev = defect(st[k]);
      cur = st[k] + "011";
      h += "t" + to_string(k + 1) + " ";
    }
  }
  printf("lists %ld\n", n);
  for (auto& k : run) printf("%d run-outs: %ld, clusters %ld\n", k.first, k.second, hit[k.first]);
}
