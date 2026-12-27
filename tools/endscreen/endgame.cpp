// Exact search at a tape end over all contents further in. If it prints SAFE, the machine never halts (see below).
//
// usage: endgame MACHINE END(L|R) Z NMAX SECONDS [below|PIECES]        g++ -O2 -std=c++17
//
// For machines that can halt only on a never-visited cell at END (holdouts/HALT_SIDE.md), so every other halt is ignored.
// The Z cells at END are exact. The rest is known only by its answers: the head goes in in one state and comes back in another. K_n is the
// minimal automaton of all sequences of (in, out) that a rest can produce whose first n cells are real cells, with anything at all behind them.
// Each time the head steps on a new cell at END, the exact part is cut back to Z cells and the rest starts afresh. Starting from the cells of the
// real run (step 10^7 on), every play is followed. SAFE at some n: no play halts, so the real run does not either.
// With "below" the head never comes back from behind the n cells. A losing play then happens on a true tape with these n cells, and SAFE is out of
// reach for this Z and every n.
// PIECES is a file with all pieces of b cells that can occur beside the head (pieces.cpp writes it); the rest is then made of these only.
// Generalises tools/crossgame/exactgame_any.cpp, which was written for one table.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <deque>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef array<int, 36> Row;  // [state going in * 6 + state coming out] -> next, -1 if impossible

int W[6][2], D[6][2], N[6][2];
double limit;
double now() { return (double)clock() / CLOCKS_PER_SEC; }

struct VH {
  size_t operator()(const vector<int>& v) const {
    u64 h = v.size();
    for (int x : v) h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2), h *= 0xBF58476D1CE4E5B9ULL;
    return h ^ h >> 31;
  }
};

// The pieces of b cells that may occur in the rest (all of them if no list is given), as a graph on pieces of b - 1 cells
int B = 1;
vector<vector<pair<int, int>>> next_cell{{{0, 0}, {1, 0}}};  // piece -> (cell, next piece)
unordered_map<string, int> piece{{"", 0}};
vector<int> start_of;  // piece in front of the rest -> state of K

vector<Row> minimise(const vector<Row>& d) {
  int n = d.size(), k = 1;
  vector<int> cl(n, 0);
  while (true) {
    unordered_map<vector<int>, int, VH> id;
    vector<int> c2(n);
    for (int i = 0; i < n; i++) {
      vector<int> r{cl[i]};
      for (int t : d[i]) r.push_back(t < 0 ? -1 : cl[t]);
      c2[i] = id.insert({r, (int)id.size()}).first->second;
    }
    int k2 = id.size();
    cl = c2;
    if (k2 == k) break;
    k = k2;
  }
  for (int& a : start_of) a = cl[a];
  vector<int> name(k, -1), rep;
  for (int i = 0; i < n; i++)
    if (name[cl[i]] < 0) name[cl[i]] = rep.size(), rep.push_back(i);
  for (int& a : start_of) a = name[a];
  vector<Row> o(k);
  for (int a = 0; a < k; a++)
    for (int j = 0; j < 36; j++) o[a][j] = d[rep[a]][j] < 0 ? -1 : name[cl[d[rep[a]][j]]];
  return o;
}

// One more real cell in front of the rest. A state is a set of (cell, state of K); false if it takes too long.
bool deeper(vector<Row>& K, bool below) {
  int k = K.size();
  vector<array<vector<pair<int, int>>, 6>> R(2 * k);
  vector<char> done(2 * k, 0);
  auto answers = [&](int a) {
    if (done[a]) return;
    done[a] = 1;
    for (int x = 0; x < 6; x++) {
      set<array<int, 3>> seen;
      vector<array<int, 3>> todo{{a % 2, x, a / 2}};
      auto& out = R[a][x];
      while (!todo.empty()) {
        auto e = todo.back();
        todo.pop_back();
        if (!seen.insert(e).second) continue;
        int b = e[0], s = e[1];
        if (N[s][b] < 0) continue;
        if (D[s][b] < 0) out.push_back({N[s][b], e[2] * 2 + W[s][b]});
        else
          for (int y = 0; y < 6; y++)
            if (K[e[2]][N[s][b] * 6 + y] >= 0) todo.push_back({W[s][b], y, K[e[2]][N[s][b] * 6 + y]});
      }
      sort(out.begin(), out.end());
      out.erase(unique(out.begin(), out.end()), out.end());
    }
  };
  unordered_map<vector<int>, int, VH> id;
  vector<vector<int>> S;
  auto get = [&](vector<int>& a) {
    sort(a.begin(), a.end());
    a.erase(unique(a.begin(), a.end()), a.end());
    auto it = id.find(a);
    if (it != id.end()) return it->second;
    S.push_back(a);
    return id[a] = S.size() - 1;
  };
  set<int> into;
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++)
      if (N[s][b] >= 0 && D[s][b] > 0) into.insert(N[s][b]);
  vector<int> now_start(start_of.size());
  for (size_t c = 0; c < start_of.size(); c++) {
    vector<int> first;
    for (auto& e : next_cell[c]) first.push_back(start_of[e.second] * 2 + e.first);
    now_start[c] = get(first);
  }
  start_of = now_start;
  vector<Row> d;
  for (size_t i = 0; i < S.size(); i++) {
    if (now() > limit || S.size() > 3000000) return false;
    Row r;
    r.fill(-1);
    auto cur = S[i];
    for (int x : into) {
      vector<int> o[6];
      for (int a : cur) {
        answers(a);
        for (auto& e : R[a][x]) o[e.first].push_back(e.second);
      }
      for (int y = 0; y < 6; y++)
        if (o[y].size()) r[x * 6 + y] = get(o[y]);
    }
    d.push_back(r);
  }
  K = minimise(d);
  return true;
}

struct Game {
  const vector<Row>& K;
  size_t Z;
  vector<string> words;
  unordered_map<string, int> num;
  struct Node { int z, q, s, from; char in, out; };
  vector<Node> nodes;
  unordered_set<u64> seen, begun;
  deque<pair<int, int>> begin;  // exact part when the head stands on a new cell, state
  long losing = 0;
  string play;

  int word(const string& t) {
    auto it = num.find(t);
    if (it != num.end()) return it->second;
    words.push_back(t);
    return num[t] = words.size() - 1;
  }
  void start(const string& t, int s) {
    if (!piece.count(t.substr(Z - B + 1, B - 1))) return;  // this piece cannot occur
    int z = word(t.substr(0, Z));
    if (begun.insert((u64)z << 3 | s).second) begin.push_back({z, s});
  }
  // the head at position p of the exact part t (p = -1: on the new cell); follow it until it leaves, reaches a new cell or halts
  void follow(string t, int p, int s, int q, int from, char in, char out) {
    bool fresh = p < 0;
    if (fresh) t = "0" + t, p = 0;
    for (long k = 0; k < 2000000; k++) {
      if (p < 0) { start(t, s); return; }
      if (p == (int)t.size()) {
        u64 key = (u64)word(t) << 34 | (u64)q << 3 | s;
        if (seen.insert(key).second) nodes.push_back({word(t), q, s, from, in, out});
        return;
      }
      int b = t[p] - '0';
      if (N[s][b] < 0) {
        if (p || k) return;  // not on a never-visited cell: does not happen in the real run
        losing++;
        string w;
        for (int j = from; j >= 0; j = nodes[j].from)
          if (nodes[j].in) w = string() + nodes[j].in + nodes[j].out + w;
        if (in) w += string() + in + out;
        if (losing == 1 || w.size() < play.size()) play = w;
        return;
      }
      t[p] = '0' + W[s][b], p += D[s][b], s = N[s][b];
    }
    // runs for ever inside the exact part, or very long: count it as lost
    losing++;
  }
  bool run() {  // false if stopped
    size_t i = 0;
    while (!begin.empty() || i < nodes.size()) {
      if (now() > limit || nodes.size() > 20000000) return false;
      if (losing > 20) return true;
      if (!begin.empty()) {
        auto a = begin.front();
        begin.pop_front();
        follow(words[a.first], -1, a.second, start_of[piece[words[a.first].substr(Z - B + 1)]], -1, 0, 0);
        continue;
      }
      Node g = nodes[i];
      for (int y = 0; y < 6; y++) {
        int q = K[g.q][g.s * 6 + y];
        if (q >= 0) follow(words[g.z], (int)words[g.z].size() - 1, y, q, i, 'A' + g.s, 'A' + y);
      }
      i++;
    }
    return true;
  }
};

int main(int argc, char** argv) {
  if (argc < 6) return 1;
  bool mir = argv[2][0] == 'R', below = argc > 6 && !strcmp(argv[6], "below");
  size_t Z = atoi(argv[3]);
  int nmax = atoi(argv[4]);
  limit = atof(argv[5]);
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char* p = argv[1] + s * 7 + b * 3;
      if (p[0] == '-') { N[s][b] = -1; continue; }
      W[s][b] = p[0] - '0', D[s][b] = (p[1] == 'R') != mir ? 1 : -1, N[s][b] = p[2] - 'A';
    }
  if (argc > 6 && !below) {
    next_cell.clear(), piece.clear();
    auto id = [&](const string& t) {
      auto it = piece.insert({t, (int)piece.size()});
      if (it.second) next_cell.push_back({});
      return it.first->second;
    };
    FILE* f = fopen(argv[6], "r");
    char line[100];
    while (f && fscanf(f, "%99s", line) == 1) {
      string t = line;
      B = t.size();
      int a = id(t.substr(0, B - 1)), b = id(t.substr(1));
      next_cell[a].push_back({t.back() - '0', b});
    }
    if (next_cell.empty() || Z < (size_t)B) return 1;
  }
  start_of.assign(piece.size(), 0);
  // the real run up to its first step on a new cell at END after step 10^7 (or the last one after step 10^5, if there is no later one in reach)
  const long O = 1 << 25;
  vector<unsigned char> tape(2 * O);
  long h = O, lo = h;
  int q = 0;
  int at = -1;
  string real;
  for (long i = 0; i < 4000000000L; i++) {
    int b = tape[h];
    tape[h] = W[q][b], h += D[q][b], q = N[q][b];
    if (h < lo) {
      lo = h;
      if (i > 100000) {
        real.clear(), at = q;
        for (size_t j = 1; j <= Z; j++) real += char('0' + tape[lo + j]);
      }
      if (i > 10000000) break;
    }
    if (h < 2 || h > 2 * O - 2) break;
  }
  if (at < 0) { printf("%s %s no visit\n", argv[1], argv[2]); return 0; }
  limit += now();
  vector<Row> K(1);
  K[0].fill(-1);
  if (!below)
    for (int s = 0; s < 6; s++)
      for (int b = 0; b < 2; b++)
        if (N[s][b] >= 0 && D[s][b] > 0)
          for (int s2 = 0; s2 < 6; s2++)
            for (int b2 = 0; b2 < 2; b2++)
              if (N[s2][b2] >= 0 && D[s2][b2] < 0) K[0][N[s][b] * 6 + N[s2][b2]] = 0;
  string sizes, verdict = "stopped", play;
  for (int n = 0;; n++) {
    Game g{K, Z};
    g.start(real, at);
    bool full = g.run();
    sizes += " " + to_string(K.size());
    if (full && !g.losing && !below) { verdict = "SAFE n=" + to_string(n) + " configurations " + to_string(g.nodes.size()); break; }
    if (full && g.losing) verdict = "loses n=" + to_string(n), play = g.play;
    if (!full) { verdict += ", game too large at n=" + to_string(n); break; }
    if (below && g.losing) break;
    if (n == nmax) break;
    if (!deeper(K, below)) { verdict += ", automaton too large at n=" + to_string(n + 1); break; }
  }
  printf("%s %s Z=%zu%s: %s %s | states%s\n", argv[1], argv[2], Z, below ? " below" : "", verdict.c_str(), play.substr(0, 80).c_str(), sizes.c_str());
}
