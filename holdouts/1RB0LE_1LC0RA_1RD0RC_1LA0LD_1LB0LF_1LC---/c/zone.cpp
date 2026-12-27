// The settled zone of 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- (start state 0 = A) and of its twin
// 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- (the same table in a mirror, start state 4 = E).
// At every visit to the left end the tape is read as 11100100, a word in u = 101100 and v = 0101101, and a rest.  Then
// the hypothesis `Ret` of lean/Zone.lean is tested: from the inner edge of the zone the head must come back with a new
// header, without entering the zone.  k is the smallest number of letters that must be counted to the rest for that.
// g++ -O2 -o zone zone.cpp && ./zone START STEPS
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using std::string;
static const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
static int nx[12], wr[12], mv[12];
static const int N = 1 << 18;
static unsigned char t[N], q[N];

// Does the head come back out of `rest` without entering the zone?
static bool ret(const string &rest) {
  const char *foot = "10101001000", *hdr = "11100100";
  int o = N / 4, h = o + 11, s = 2, hi = o + 11 + rest.size();
  for (int j = 0; j < 11; j++) q[o + j] = foot[j] - '0';
  for (size_t j = 0; j < rest.size(); j++) q[o + 11 + j] = rest[j] - '0';
  bool ok = false;
  for (;;) {
    int i = 2 * s + q[h];
    if (nx[i] < 0) { puts("HALT in a test"); exit(1); }
    q[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h > hi) hi = h;
    if (h == o) {
      ok = s == 2;
      for (int j = 0; j < 8; j++) ok = ok && q[o + j] == hdr[j] - '0';
      if (ok) break;
    }
    if (h < o) break;
  }
  for (int j = o - 1; j <= hi; j++) q[j] = 0;
  return ok;
}

int main(int c, char **v) {
  for (int i = 0; i < 12; i++) {
    const char *p = M + (i / 2) * 7 + (i & 1) * 3;
    nx[i] = p[0] == '-' ? -1 : p[2] - 'A'; wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1;
  }
  int s = atoi(v[1]), h = N / 2, lo = h, hi = h, ext = 0;
  long steps = atof(v[2]), visits = 0, two = 0, same = 0;
  std::map<int, long> K, shift; std::vector<int> edge; int last = 0;
  for (long k = 1; k <= steps; k++) {
    int i = 2 * s + t[h];
    if (nx[i] < 0) { printf("HALT at step %ld\n", k); return 1; }
    t[h] = wr[i]; h += mv[i]; s = nx[i];
    if (h > hi) hi = h;
    if (h - lo > ext) ext = h - lo;
    if (h < lo) lo = h;
    if (h > lo || ext <= 40) continue;  // a visit: back at the outermost cell after an excursion of over 40 cells
    ext = 0;
    string w;
    for (int j = lo; j <= hi; j++) w += char('0' + t[j]);
    if (s != 2 || w.compare(0, 8, "11100100")) continue;
    std::vector<int> cut{8};
    for (int j = 8;;) {
      if (!w.compare(j, 6, "101100")) j += 6; else if (!w.compare(j, 7, "0101101")) j += 7; else break;
      cut.push_back(j);
    }
    int n = cut.size() - 1, best = -1;
    for (int d = 0; d <= n && d < 5 && best < 0; d++) if (ret(w.substr(cut[n - d]))) best = d;
    if (visits++) shift[lo - last]++;
    last = lo; K[best]++;
    if (best < 0) printf("step %ld: %d letters, the head goes in deeper\n", k, n);
    edge.push_back(lo + cut[n]);
    if (visits > 2) { two++; same += edge[visits - 1] == edge[visits - 3]; }
  }
  printf("%ld visits; the end moves by", visits);
  for (auto &x : shift) printf(" %d (%ld times)", x.first, x.second);
  printf("\ninner edge back at the same cell after two visits: %ld of %ld\n", same, two);
  for (auto &x : K) printf("letters counted to the rest %d: %ld visits\n", x.first, x.second);
}
