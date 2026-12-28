// Closed tape sets whose memory of each side is the nearest K cells after repeated words have been cut down.
//
// The memory of a side is the string of its cells, the nearest one last.  When it ends with C+1 copies of a word of p
// cells (P0 <= p <= P1) one copy is dropped, again and again; then the last K cells are kept.  With H > 0 every cell also
// remembers the last H (at most 2) states that wrote it.  A cell read back may be any cell that was ever pushed there (every way into
// the memory is recorded), so the set covers the whole run from the blank tape.  If it closes without the halting
// transition the machine never halts.
//
//   g++ -O2 -march=native -std=c++17 -o collapse_ctl collapse_ctl.cpp && ./collapse_ctl LIMIT K C P0 P1 H < machines.txt
//
// Prints CLOSED (never halts, trusted C++) or LIMIT (more than LIMIT configurations) for a machine, nothing if the set
// contains a halt, and the three totals.  Memory: about 30 bytes per configuration.
// Results on the open holdouts: holdouts/COLLAPSE_SCREEN.md.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef unsigned u32;
const u32 NONE = ~0u;
int W[6][2], D[6][2], Q[6][2], K, C, P0, P1, HIST = 1, SYM = 2;
struct Side {
  vector<string> name;
  unordered_map<string, int> number;
  vector<vector<int>> after, into;
  vector<u32> waiting;
  int memory(const string& s) {
    auto r = number.emplace(s, name.size());
    if (r.second) {
      name.push_back(s);
      after.push_back(vector<int>(SYM, -1));
      into.push_back({});
      waiting.push_back(NONE);
    }
    return r.first->second;
  }
  int next(int a, int c) {
    if (after[a][c] >= 0) return after[a][c];
    string s = name[a] + char('0' + c);
    for (bool again = true; again;) {
      again = false;
      int n = s.size();
      for (int p = P0; p <= P1 && p * (C + 1) <= n && !again; p++) {
        again = true;
        for (int i = n - 1; i >= n - p * C && again; i--) again = s[i] == s[i - p];
        if (again) s.erase(n - p);
      }
    }
    if ((int)s.size() > K) s = s.substr(s.size() - K);
    int r = memory(s);
    return after[a][c] = r;
  }
};
int main(int c, char** v) {
  if (c < 7 || atoi(v[6]) > 2) {
    fprintf(stderr, "collapse_ctl LIMIT K C P0 P1 H < machines (H at most 2)\n");
    return 2;
  }
  size_t limit = atof(v[1]);
  K = atoi(v[2]);
  C = atoi(v[3]);
  P0 = atoi(v[4]);
  P1 = atoi(v[5]);
  for (int i = 0; i < atoi(v[6]); i++) HIST *= 7;
  SYM = 2 * HIST;
  string tm;
  size_t size = 1;
  while (size < limit * 1.6) size *= 2;
  vector<u32> table(size), later, open;
  vector<u64> all;
  int nh = 0, nl = 0, nc = 0;
  while (cin >> tm) {
    for (int s = 0; s < 6; s++)
      for (int b = 0; b < 2; b++) {
        const char* p = tm.c_str() + 7 * s + 3 * b;
        W[s][b] = p[0] == '1';
        D[s][b] = p[1] == 'R' ? 1 : -1;
        Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
      }
    Side S[2];
    int blank[2];
    for (int d = 0; d < 2; d++) {
      blank[d] = S[d].memory("");
      for (int i = 0; i < 200; i++) blank[d] = S[d].next(blank[d], 0);
      S[d].into[blank[d]].push_back(SYM * blank[d]);
    }
    fill(table.begin(), table.end(), NONE);
    later.clear();
    open.clear();
    all.clear();
    auto add = [&](int q, int d, int l, int r) {
      const u64 k = (u64)l << 34 | (u64)r << 4 | (q * 2 + d);
      u64 h = k * 0x9E3779B97F4A7C15ull;
      for (h ^= h >> 29;; h++) {
        u32& e = table[h & (size - 1)];
        if (e == NONE) {
          e = all.size();
          open.push_back(e);
          all.push_back(k);
          later.push_back(NONE);
          return;
        }
        if (all[e] == k) return;
      }
    };
    vector<pair<u64, int>> pending;
    auto push = [&](int d, int a, int cell) {
      const int n = S[d].next(a, cell), e = SYM * a + cell;
      auto& I = S[d].into[n];
      if (find(I.begin(), I.end(), e) == I.end()) {
        I.push_back(e);
        for (u32 x = S[d].waiting[n]; x != NONE; x = later[x]) pending.push_back({all[x], e});
      }
      return n;
    };
    bool halt = false;
    auto read = [&](u64 k, int e) {
      const int q = k >> 1 & 7, d = k & 1, cell = e % SYM & 1, past = e % SYM / 2;
      int m[2] = {(int)(k >> 34), (int)(k >> 4 & ((1 << 30) - 1))};
      if (Q[q][cell] < 0) {
        halt = true;
        return;
      }
      m[d] = e / SYM;
      const int to = D[q][cell] > 0 ? 0 : 1;
      m[to] = push(to, m[to], W[q][cell] + 2 * ((past * 7 + q + 1) % HIST));
      add(Q[q][cell], 1 - to, m[0], m[1]);
    };
    add(0, 1, blank[0], blank[1]);
    while (!halt && (!open.empty() || !pending.empty()) && all.size() < limit) {
      if (!pending.empty()) {
        auto x = pending.back();
        pending.pop_back();
        read(x.first, x.second);
        continue;
      }
      const u32 i = open.back();
      open.pop_back();
      const u64 k = all[i];
      const int d = k & 1, m = d ? k >> 4 & ((1 << 30) - 1) : k >> 34;
      later[i] = S[d].waiting[m];
      S[d].waiting[m] = i;
      for (size_t j = 0; j < S[d].into[m].size() && !halt; j++) read(k, S[d].into[m][j]);
    }
    if (halt)
      nh++;
    else if (open.empty() && pending.empty()) {
      nc++;
      printf("CLOSED %s K%d C%d P%d-%d H%s: %zu, %zu %zu\n", tm.c_str(), K, C, P0, P1, v[6], all.size(), S[0].name.size(),
             S[1].name.size());
      fflush(stdout);
    } else {
      nl++;
      printf("LIMIT %s\n", tm.c_str());
      fflush(stdout);
    }
  }
  printf("K%d C%d P%d-%d H%s: halt %d limit %d closed %d\n", K, C, P0, P1, v[6], nh, nl, nc);
}
