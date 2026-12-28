// Is there a closed set of situations when each side of the head is known only through a short memory that counts repeats in steps?
// Read a side from its far end to the head.  Whenever the cells read so far end in C + 1 copies of a word of 6 cells, one copy is dropped
// (so a repeated word of 1, 2, 3 or 6 cells loses 6 cells at a time); of what is left the last K cells are kept.
// The set starts from blank tape and takes in everything the moves can reach when a side may be any tape seen with that memory.
// Every situation in it is forced for this K and C, so HALT rules the setting out; CLOSED would prove that the machine never halts.
//   g++ -O2 -march=native -o closure_repeats closure_repeats.cpp && ./closure_repeats KL CL KR CR LIMIT(millions of situations) [H]
// With H > 0 every cell also carries the last H states that wrote it.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef unsigned u32;
const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
const u32 NONE = ~0u;
int W[6][2], D[6][2], Q[6][2];
int HIST = 1, SYM = 2;                              // number of histories, of symbols (cell + 2 * history)

struct Side {
  int K, C;
  vector<string> name;
  unordered_map<string, int> number;
  vector<vector<int>> after;
  vector<vector<int>> into;                         // SYM * memory before the nearest cell + that cell
  vector<u32> waiting;                              // first situation that reads this memory
  int memory(const string &s) {
    auto r = number.emplace(s, name.size());
    if (r.second) { name.push_back(s); after.push_back(vector<int>(SYM, -1)); into.push_back({}); waiting.push_back(NONE); }
    return r.first->second;
  }
  int next(int a, int cell) {
    if (after[a][cell] >= 0) return after[a][cell];
    string s = name[a] + char('0' + cell);
    const int n = s.size();
    if (n >= 6 * (C + 1)) {
      bool same = true;
      for (int i = n - 1; i >= n - 6 * C && same; i--) same = s[i] == s[i - 6];
      if (same) s.erase(n - 6);
    }
    if ((int)s.size() > K) s = s.substr(s.size() - K);
    const int r = memory(s);
    return after[a][cell] = r;
  }
};

int main(int c, char **v) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = M + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  for (int i = 0; c > 6 && i < atoi(v[6]); i++) HIST *= 7;
  SYM = 2 * HIST;
  Side S[2];
  int blank[2];
  for (int d = 0; d < 2; d++) {
    S[d].K = atoi(v[1 + 2 * d]); S[d].C = atoi(v[2 + 2 * d]);
    blank[d] = S[d].memory("");
    for (int i = 0; i < 200; i++) blank[d] = S[d].next(blank[d], 0);
    S[d].into[blank[d]].push_back(SYM * blank[d]);
  }
  const size_t limit = atof(v[5]) * 1e6;
  size_t size = 1;
  while (size < limit * 1.6) size *= 2;
  vector<u32> table(size, NONE), later, open;       // later: next situation that reads the same memory
  vector<u64> all;                                  // left memory, right memory, 2 * state + side to read
  auto add = [&](int q, int d, int l, int r) {
    const u64 k = (u64)l << 34 | (u64)r << 4 | (q * 2 + d);
    u64 h = k * 0x9E3779B97F4A7C15ull;
    for (h ^= h >> 29;; h++) {
      u32 &e = table[h & (size - 1)];
      if (e == NONE) { e = all.size(); open.push_back(e); all.push_back(k); later.push_back(NONE); return; }
      if (all[e] == k) return;
    }
  };
  vector<pair<u64, int>> pending;
  auto push = [&](int d, int a, int cell) {
    const int n = S[d].next(a, cell), e = SYM * a + cell;
    auto &I = S[d].into[n];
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
    if (Q[q][cell] < 0) { halt = true; return; }
    m[d] = e / SYM;
    const int to = D[q][cell] > 0 ? 0 : 1;          // the written cell goes to the side the head leaves behind
    m[to] = push(to, m[to], W[q][cell] + 2 * ((past * 7 + q + 1) % HIST));
    add(Q[q][cell], 1 - to, m[0], m[1]);
  };
  add(0, 1, blank[0], blank[1]);
  while (!halt && (!open.empty() || !pending.empty()) && all.size() < limit) {
    if (!pending.empty()) { auto x = pending.back(); pending.pop_back(); read(x.first, x.second); continue; }
    const u32 i = open.back();
    open.pop_back();
    const u64 k = all[i];
    const int d = k & 1, m = d ? k >> 4 & ((1 << 30) - 1) : k >> 34;
    later[i] = S[d].waiting[m];
    S[d].waiting[m] = i;
    for (size_t j = 0; j < S[d].into[m].size() && !halt; j++) read(k, S[d].into[m][j]);
  }
  printf("KL %d CL %d KR %d CR %d: %zu situations, %zu and %zu memories: %s\n", S[0].K, S[0].C, S[1].K, S[1].C, all.size(),
         S[0].name.size(), S[1].name.size(), halt ? "HALT" : open.empty() && pending.empty() ? "CLOSED" : "limit reached, undecided");
}
