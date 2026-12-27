// How many letters of the settled zone are laid down by the six fronts of lean/Copy.lean.
// 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- from START 0; its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- from 4.
// At every visit to the left end the tape is read as 11100100, a word in u = 101100 and v = 0101101 (the zone), and a rest.
// If the rest is a front with a letter behind it, Copy.lean says which letter the front gives to the zone, provided that the
// head is sent back from behind.  A letter of the zone counts as laid down by a front if this is what happened (within 6
// visits).  An epoch ends when more than half of the zone is given up; then its longest zone is counted.
// g++ -O2 -std=c++17 -o copy copy.cpp && ./copy START STEPS        e.g. ./copy 0 2.6e9
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using std::string;
static const int T[6][2][3] = {{{1,1,1},{0,-1,4}}, {{1,-1,2},{0,1,0}}, {{1,1,3},{0,1,2}},   // write, move, state
                               {{1,-1,0},{0,-1,3}}, {{1,-1,1},{0,-1,5}}, {{1,-1,2},{-1,0,0}}};
static const int Z = 1 << 20;
static unsigned char t[2 * Z];

static string cells(const char* p) {
  string s;
  for (; *p; p++) if (*p == 'u') s += "101100"; else if (*p == 'v') s += "0101101"; else if (*p != ' ') s += *p;
  return s;
}
struct Front { const char* name; string w; char gives, holds; };   // gives 0: the letter behind it; else the letter it holds

int main(int c, char** v) {
  if (c < 3) return puts("usage: copy START STEPS"), 1;
  int s = atoi(v[1]), h = Z, lo = h, far = 0; long N = atof(v[2]);
  std::vector<Front> F;
  for (const char* n : {"0 u 0 uv 1010 uv 1010 uv 1010 u", "0 u 0 uv 101", "0 u 0 u", "0 uv 101", "0 u"}) F.push_back({n, cells(n), 0, 0});
  F.push_back({"0 uv 101 v 101 v ... (holds one letter)", cells("0 uv 101 v 101 v 101 u 0 uv 101"), 'u', 'u'});
  F.push_back({"0 uv 101 v 101 v ... (holds one letter)", cells("0 uv 101 v 101 v 1010101 v 1000 u"), 'v', 'v'});
  struct Wait { string zone; size_t f; char next; int left; };     // a front seen, and what must come
  std::vector<Wait> waits;
  string zone; std::vector<int> by, best;                          // by: which front laid the letter down (-1: none)
  long visits = 0;
  auto report = [&](long k, const char* what) {
    std::vector<long> n(F.size(), 0); long all = 0;
    for (int f : best) if (f >= 0) n[f]++, all++;
    n[5] += n[6];
    printf("%s step %ld: %zu letters, %ld laid down by a front\n", what, k, best.size(), all);
    for (int f = 0; f < 6; f++) if (n[f]) printf("    %5ld  %s\n", n[f], F[f].name);
  };
  for (long k = 1; k <= N; k++) {
    const int* r = T[s][t[h]];
    if (r[0] < 0) return printf("HALT at step %ld\n", k), 0;
    t[h] = r[0]; h += r[1]; s = r[2];
    if (h - lo > far) far = h - lo;
    if (h < lo) lo = h;
    if (h > lo || far <= 40) continue;
    far = 0;
    auto is = [&](int at, const string& w) { for (size_t i = 0; i < w.size(); i++) if (t[at + i] != w[i] - '0') return false; return true; };
    if (s != 2 || !is(lo, "11100100")) continue;
    visits++;
    string z; int j = lo + 8;
    for (;;) if (is(j, "101100")) z += 'u', j += 6; else if (is(j, "0101101")) z += 'v', j += 7; else break;
    if (best.size() > 30 && z.size() < best.size() / 2) report(k, "epoch until"), best.clear(), waits.clear();
    size_t p = 0; while (p < z.size() && p < zone.size() && z[p] == zone[p]) p++;
    by.resize(std::min(by.size(), p)); by.resize(z.size(), -1); zone = z;
    for (auto& w : waits) {
      w.left--;
      const Front& f = F[w.f]; char give = f.gives ? f.gives : w.next;
      if (z.size() != w.zone.size() + 1 || z.back() != give || z.compare(0, w.zone.size(), w.zone)) continue;
      size_t g = f.gives ? (w.next == 'u' ? 5 : 6) : w.f;           // the front that must stand there now
      if (is(j, F[g].w)) by.back() = w.f, w.left = 0;
    }
    waits.erase(std::remove_if(waits.begin(), waits.end(), [](const Wait& w) { return w.left <= 0; }), waits.end());
    for (size_t f = 0; f < F.size(); f++) if (is(j, F[f].w)) {
      int e = j + F[f].w.size(); char a = is(e, "101100") ? 'u' : is(e, "0101101") ? 'v' : 0;
      if (a) waits.push_back({z, f, a, 6});
    }
    if (z.size() >= best.size()) best = by;
  }
  report(N, "still running at"); printf("%ld visits\n", visits);
}
