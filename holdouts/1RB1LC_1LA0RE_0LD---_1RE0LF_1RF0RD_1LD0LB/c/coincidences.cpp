// 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB: random clean lists, with the first block forced to run out at chosen
// moments (mostly near the last place).  Counts how many run-outs are needed before the junction meets 01111. usage:
// coincidences SEED SECONDS
#include <bits/stdc++.h>
using namespace std;
typedef string str;
static const char* TM = "1RB1LC1LA0RE0LD---1RE0LF1RF0RD1LD0LB";
// one sweep on cells: x = tape right of D>0 ; first block large enough. returns "" on halt/none
static bool sw(str& x, bool& h) {
  if (x.size() > 4600) return false;
  static char t[8000];
  memset(t, 0, 8000);
  int p = 3000, q = 3;
  for (size_t i = 0; i < x.size(); i++) t[p + 1 + i] = x[i] - '0';
  int lo = p, hi = p + x.size(), end = hi;
  for (int n = 0; n < 2000000; n++) {
    const char* a = TM + 6 * q + 3 * t[p];
    if (a[0] == '-') {
      h = true;
      return false;
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    hi = max(hi, p);
    if (p >= end - 1 || p < 5) return false;
    if (p < lo) {
      lo = p;
      if (q == 3) {
        x.assign(hi - p, '0');
        for (int i = p + 1; i <= hi; i++) x[i - p - 1] += t[i];
        return true;
      }
    }
  }
  return false;
}
// position: junction word after blocks and separators
static str junc(const str& x, size_t& pos) {
  size_t i = 0;
  for (;;) {
    if (x.compare(i, 2, "10") == 0)
      i += 2;
    else if (x.compare(i, 5, "01100") == 0)
      i += 5;
    else
      break;
  }
  pos = i;
  return x.substr(i, 8);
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
    int K = 1 + lrand48() % 4, B = 2 + lrand48() % 4;
    str s, h;
    for (int i = 0; i < K; i++) {
      int b = 1 + lrand48() % B;
      h += to_string(b) + " ";
      for (int j = 0; j < b; j++) s += "10";
      s += "01100";
    }
    for (int i = 0; i < 40; i++) s += "10";
    s += "01100";
    long back = -1;  // distance of the last freeze from the right end
    for (int d = 0; d < 9; d++) {
      run[d]++;
      str cur = "10101" + s;
      vector<str> st;
      vector<int> near;
      bool hal = false;
      str how;
      for (int t = 0; t < 300; t++) {
        size_t pos;
        str j = junc(cur, pos);
        if (pos + 16 >= cur.size() || cur.size() > 4500) break;
        if (j.compare(0, 5, "01111") == 0) {
          hal = true;
          how = " junction " + cur.substr(pos > 10 ? pos - 10 : 0, 40);
          break;
        }
        long dist = cur.size() - pos;
        if (t) {
          st.push_back(cur);
          if (back >= 0 && labs(dist - back) <= 14) near.push_back(st.size() - 1);
        }
        str full = str("10101001100") + cur;
        bool ha = false;
        if (!sw(full, ha)) {
          if (ha) {
            hal = true;
            how = " halt " + cur.substr(pos > 10 ? pos - 10 : 0, 40);
          }
          break;
        }
        if (full.compare(0, 9, "101001100")) break;
        cur = full.substr(9);
      }
      if (hal) {
        hit[d]++;
        if (!ex.count(d)) {
          ex[d] = h + how;
          printf("after %d freezes: list %s\n", d, ex[d].c_str());
          fflush(stdout);
        }
        break;
      }
      if (st.empty()) break;
      int k = near.size() && drand48() < .8 ? near[lrand48() % near.size()] : lrand48() % st.size();
      s = st[k];
      size_t pos;
      junc(s, pos);
      back = s.size() - pos;
      h += "t" + to_string(k + 1) + " ";
    }
  }
  printf("lists %ld\n", n);
  for (auto& k : run) printf("%d freezes: fronts %ld clusters %ld\n", k.first, k.second, hit[k.first]);
}
