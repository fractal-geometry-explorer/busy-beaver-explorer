// Recursive rules on half a tape, found from a machine's table.
//
// Cut one side of the tape into words ("tiles") of w cells from a small set S. The head enters a tile from the near side
// in state q, may go on into the next tile any number of times, and each time comes back in one fixed state r. If for a set Q
// of entry states every tile of S becomes a tile of S again, only states of Q are sent on, and the head always leaves in
// state r, then each entry state is a move with a rule like  q(t rest) = t' (q1 q2 ... rest):  the tiles near the head never
// depend on the tiles behind them, for any number of tiles. The rules follow from the table; only the share of the tape is measured.
//
//   g++ -O2 -o tilerules tilerules.cpp && ./tilerules 20000000 < machines.txt
//
// One line per machine: the share of the tape (mean over samples of the second half of the run) that is one stretch of
// tiles of S with each of the tiles common enough, then side, return state and rules, "D01>11E" for: D on tile 01 leaves 11
// and sends on E. Tiles are read from the side of the head outwards.
#include <algorithm>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

struct Machine {
  int write[6][2], dir[6][2], next[6][2];
  explicit Machine(const string &text) {
    for (int q = 0; q < 6; q++)
      for (int b = 0; b < 2; b++) {
        const char *t = text.data() + 7 * q + 3 * b;
        next[q][b] = t[0] == '-' ? -1 : t[2] - 'A';
        write[q][b] = t[0] == '1';
        dir[q][b] = t[1] == 'R' ? 1 : -1;
      }
  }
};

struct Move { bool ok = false; int tile = 0; vector<int> sent; };

// cell 0 of a tile is the one nearest the entry side
static Move act(const Machine &m, int side, int w, int tile, int q, int ret) {
  Move r;
  int pos = 0;
  for (int n = 0; n < 400; n++) {
    if (pos < 0) { r.ok = q == ret; r.tile = tile; return r; }
    if (pos >= w) {
      r.sent.push_back(q);
      if (r.sent.size() > 12) return r;
      q = ret; pos = w - 1;
      continue;
    }
    int b = tile >> pos & 1;
    if (m.next[q][b] < 0) return r;
    tile = (tile & ~(1 << pos)) | (m.write[q][b] << pos);
    pos += m.dir[q][b] * side;
    q = m.next[q][b];
  }
  return r;
}

static vector<vector<unsigned char>> samples(const Machine &m, long steps) {
  const int CAP = 1 << 22;
  static vector<unsigned char> tape;
  tape.assign(CAP, 0);
  int h = CAP / 2, lo = h, hi = h, q = 0;
  long next = steps / 2;
  vector<vector<unsigned char>> out;
  for (long i = 0; i < steps; i++) {
    int b = tape[h];
    if (m.next[q][b] < 0) break;
    tape[h] = m.write[q][b]; h += m.dir[q][b]; q = m.next[q][b];
    lo = min(lo, h); hi = max(hi, h);
    if (h < 2 || h >= CAP - 2) break;
    if (i == next) { out.emplace_back(tape.begin() + lo, tape.begin() + hi + 1); next += steps / 24 + 1; }
  }
  return out;
}

// longest stretch of tiles of S, counted at most 6 times the cells of its rarest tile
static double share(const vector<vector<unsigned char>> &tapes, int side, int w, int S) {
  double sum = 0;
  for (auto &T : tapes) {
    int L = T.size(), best = 0;
    for (int o = 0; o < w; o++) {
      int run = 0;
      map<int, int> count;
      for (int i = o; i + w <= L; i += w) {
        int t = 0;
        for (int j = 0; j < w; j++) t |= (side > 0 ? T[i + j] : T[i + w - 1 - j]) << j;
        if (S >> t & 1) { run += w; count[t]++; } else { run = 0; count.clear(); }
        if (count.size() < 2) continue;
        int rare = L;
        for (auto &c : count) rare = min(rare, c.second);
        best = max(best, min(run, rare * w * 6));
      }
    }
    sum += best / (double)L / tapes.size();
  }
  return sum;
}

int main(int argc, char **argv) {
  if (argc < 2) { cerr << "usage: tilerules STEPS < machines\n"; return 1; }
  long steps = atol(argv[1]);
  string text;
  while (cin >> text) {
    Machine m(text);
    auto tapes = samples(m, steps);
    double score = 0;
    string found;
    for (int side : {1, -1}) for (int w = 1; w <= 4; w++) {
      int W = 1 << w;
      vector<int> sets;
      for (int S = 1; S < 1 << W; S++) {
        int k = __builtin_popcount(S);
        if (k >= 2 && (w <= 3 || k <= 4)) sets.push_back(S);
      }
      for (int ret = 0; ret < 6; ret++) {
        static Move A[6][16];
        for (int q = 0; q < 6; q++) for (int t = 0; t < W; t++) A[q][t] = act(m, side, w, t, q, ret);
        for (int S : sets) {
          int Q = 63;  // the largest set of entry states that is closed
          for (bool changed = true; changed && Q;) {
            changed = false;
            for (int q = 0; q < 6; q++) for (int t = 0; t < W; t++) if ((Q >> q & 1) && (S >> t & 1)) {
              bool ok = A[q][t].ok && (S >> A[q][t].tile & 1);
              for (int x : A[q][t].sent) ok = ok && (Q >> x & 1);
              if (!ok) { Q &= ~(1 << q); changed = true; }
            }
          }
          bool sends = false, writes = false;
          ostringstream rules;
          for (int q = 0; q < 6; q++) for (int t = 0; t < W; t++) if ((Q >> q & 1) && (S >> t & 1)) {
            sends |= !A[q][t].sent.empty(); writes |= A[q][t].tile != t;
            rules << ' ' << char('A' + q);
            for (int j = 0; j < w; j++) rules << (t >> j & 1);
            rules << '>';
            for (int j = 0; j < w; j++) rules << (A[q][t].tile >> j & 1);
            for (int x : A[q][t].sent) rules << char('A' + x);
          }
          if (!sends || !writes) continue;
          double s = share(tapes, side, w, S);
          if (s > score + 0.02) {
            score = s;
            found = string(" side ") + (side > 0 ? "R" : "L") + " return " + char('A' + ret) + " |" + rules.str();
          }
        }
      }
    }
    printf("%.2f %s%s\n", score, text.c_str(), found.c_str());
    fflush(stdout);
  }
}
