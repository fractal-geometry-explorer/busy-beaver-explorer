// Which tapes can the trips of 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD--- make when the
// lengths of the long blocks are free? Two experiments, no proofs.
//
//   g++ -O2 -std=c++17 -o pieces pieces.cpp
//   python3 ../py/trip.py edges20 edges20.txt; python3 ../py/trip.py start A state.txt
//   ./pieces walls edges20.txt state.txt WALLS.txt SECONDS SEED
//   ./pieces close edges20.txt WALLS.txt K SECONDS SEED
//
// walls: collects the walls (what stands between two long blocks) of the run from blank tape
//        while the lengths of its long blocks are changed at random, then joins walls of the
//        collection with a block of 12 to 17 words between them, runs trips, cuts the tapes into
//        walls again and adds the new ones to the collection.
// close: starts with all pieces of K cells (K <= 60) of those walls, builds random tapes from
//        overlapping pieces, runs one trip, adds the new pieces, and repeats.
// Whenever a trip leaves the table, the machine itself is run on that tape: "halts" counts real
// halts, "gaps" trips that cross some cell border more than 20 times.
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

const int MAX_STATES = 256;
using StateSet = bitset<MAX_STATES>;
struct Edge {
  int from, write;
};
int num_states, done_state;
vector<int> successors[MAX_STATES][2];
vector<Edge> incoming[MAX_STATES][2];
map<int, string> left_end;  // crossing sequence at the left end -> cells a trip adds there

vector<StateSet> sets;
unordered_map<StateSet, int> set_id;
vector<array<int, 2>> next_set;
mt19937_64 rng;

int intern(const StateSet& s) {
  auto [it, fresh] = set_id.try_emplace(s, sets.size());
  if (fresh) {
    sets.push_back(s);
    next_set.push_back({-2, -2});
  }
  return it->second;
}

int advance(int set, int bit) {
  if (next_set[set][bit] != -2) return next_set[set][bit];
  StateSet out;
  for (int p = 0; p < num_states; p++)
    if (sets[set][p])
      for (int q : successors[p][bit]) out[q] = 1;
  int id = out.none() ? -1 : intern(out);
  return next_set[set][bit] = id;
}

void read_table(const char* path) {
  ifstream in(path);
  int n, p, bit, q, write, steps;
  in >> num_states >> done_state;
  if (num_states > MAX_STATES) exit(1);
  for (int i = 0; i < num_states; i++) in >> n;
  in >> n;
  while (n--) {
    in >> p >> bit >> q >> write;
    successors[p][bit].push_back(q);
    incoming[q][bit].push_back({p, write});
  }
  in >> n;
  while (n--) {
    string cells;
    in >> q >> cells >> steps;
    left_end[q] = cells;
  }
  StateSet start;
  for (auto& e : left_end) start[e.first] = 1;
  intern(start);
}

string repeat(const string& w, int n) {
  string s;
  while (n-- > 0) s += w;
  return s;
}
const string BLOCK = "11110100";
const int KEEP = 8;  // words of a block kept on each side of a wall

// The states that a long run of the word w can keep.
const vector<int>& loops(const string& w) {
  static unordered_map<string, vector<int>> memo;
  auto it = memo.find(w);
  if (it != memo.end()) return it->second;
  vector<int> r;
  for (int p = 0; p < num_states; p++) {
    if (p == done_state) continue;
    StateSet s;
    s[p] = 1;
    for (char c : w) {
      StateSet t;
      for (int a = 0; a < num_states; a++)
        if (s[a])
          for (int q : successors[a][c - '0']) t[q] = 1;
      s = t;
    }
    if (s[p]) r.push_back(p);
  }
  return memo[w] = r;
}

enum Result { TURNED, PASSED, LEFT_TABLE, NO_PATH };
// One trip. If it runs over the right end of `tape` (inside a long block), it is taken to come
// back in the usual way: B D B C (states 39, 9, 111 of the table for the three phases that occur).
Result trip(string& tape) {
  static vector<int> at;
  int n = tape.size(), end = n, q = done_state;
  at.assign(n + 1, 0);
  Result result = PASSED;
  for (int i = 0; i < n; i++) {
    at[i + 1] = advance(at[i], tape[i] - '0');
    if (at[i + 1] < 0) return LEFT_TABLE;
    if (sets[at[i + 1]][done_state]) {
      end = i + 1;
      result = TURNED;
      break;
    }
  }
  if (result == PASSED) {
    vector<int> c;
    q = -1;
    for (int p : loops(tape.substr(n - 8)))
      if (sets[at[n]][p]) {
        c.push_back(p);
        if (p == 39 || p == 9 || p == 111) q = p;
      }
    if (c.empty()) return NO_PATH;
    if (q < 0) q = c[rng() % c.size()];
  }
  for (int i = end; i-- > 0;) {
    const Edge* found = nullptr;
    for (auto& e : incoming[q][tape[i] - '0'])
      if (sets[at[i]][e.from]) {
        if (found) return NO_PATH;
        found = &e;
      }
    if (!found) return NO_PATH;
    q = found->from;
    tape[i] = '0' + found->write;
  }
  auto it = left_end.find(q);
  if (it == left_end.end()) return NO_PATH;
  tape = it->second + tape;
  return result;
}

// The machine itself, from E on the leftmost cell until it leaves the tape on the left.
bool really_halts(const string& cells) {
  static const char* table[6][2] = {{"1RB", "1RA"}, {"1LC", "0RE"}, {"1LE", "0LD"},
                                    {"0LB", "1LB"}, {"1RA", "0LF"}, {"1LD", "---"}};
  vector<char> t(20, 0);
  for (char c : cells) t.push_back(c - '0');
  size_t p = 20;
  int state = 4;
  while (p >= 20) {
    if (p >= t.size()) t.resize(p + 1000, 0);
    const char* a = table[state][int(t[p])];
    if (a[0] == '-') return true;
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    state = a[2] - 'A';
  }
  return false;
}

struct Timer {
  chrono::steady_clock::time_point t0 = chrono::steady_clock::now();
  double operator()() const {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  }
};
long trips = 0, halts = 0, gaps = 0;
// Counts a trip that left the table.
void left_table(const string& before) {
  if (really_halts(before)) {
    if (halts++ < 5) printf("HALT %s\n", before.c_str());
  } else
    gaps++;
}

struct Run {
  size_t a, b;
};
// Stretches of at least `least` cells with period 8 that a trip can cross in one way.
vector<Run> runs(const string& t, size_t least) {
  vector<Run> r;
  size_t n = t.size();
  for (size_t i = 0; i + 16 <= n;) {
    size_t j = i + 8;
    while (j < n && t[j] == t[j - 8]) j++;
    if (j - i >= least && !loops(t.substr(i, 8)).empty()) {
      r.push_back({i, j});
      i = j;
    } else
      i++;
  }
  return r;
}
string greatest_rotation(const string& w) {
  string best = w, x = w;
  for (int i = 0; i < 8; i++) {
    x = x.substr(1) + x[0];
    best = max(best, x);
  }
  return best;
}

vector<string> walls;
unordered_set<string> known;
unordered_map<string, vector<int>> by_left_block;
void cut_into_walls(const string& t) {
  auto r = runs(t, 72);
  for (size_t i = 0; i + 1 < r.size(); i++) {
    size_t x = r[i].b - 8 * KEEP, y = r[i + 1].a + 8 * KEEP;
    if (r[i].b < size_t(8 * KEEP) || y > t.size()) continue;
    for (int k = 0; k < 8 && x > 0 && t.substr(x, 8) != greatest_rotation(t.substr(x, 8)); k++) x--;
    string w = t.substr(x, y - x);
    if (w.size() > 700 || !known.insert(w).second) continue;
    by_left_block[greatest_rotation(w.substr(0, 8))].push_back(walls.size());
    walls.push_back(w);
  }
}
// Puts the wall w behind t, with `words` words of the common block between them.
bool join(string& t, const string& w, int words) {
  string block = t.substr(t.size() - 8), first = w.substr(0, 8);
  vector<int> phases;
  for (int i = 0; i < 8; i++)
    if ((block + block).substr(i, 8) == first) phases.push_back(i);
  if (phases.empty()) return false;
  size_t i = 0;
  while (w.compare(i, 8, first) == 0) i += 8;
  t.erase(t.size() - 8 * KEEP);
  t += repeat(block, words) + block.substr(0, phases[rng() % phases.size()]) + w.substr(i);
  return true;
}
// New random lengths for the long blocks of a whole tape.
string change_lengths(const string& t) {
  string out;
  size_t i = 0;
  for (auto r : runs(t, 160)) {
    if (r.a < i) continue;
    string w = t.substr(r.a, 8);
    bool ones = w == "11111111", block = greatest_rotation(w) == BLOCK;
    if (!ones && !block) continue;
    out += t.substr(i, r.a - i);
    int words = 20 + rng() % (rng() % 4 ? 60 : 600);
    out += repeat(w, words) + w.substr(0, ones ? rng() % 8 : (r.b - r.a) % 8);
    i = r.b;
  }
  return out + t.substr(i);
}

void collect_walls(const char* state, const char* out, double limit) {
  Timer time;
  ifstream in(state);
  string line, cells;
  getline(in, line);
  in >> cells;
  string tape = cells;
  while (time() < limit / 4) {
    if (rng() % 300 == 0) tape = change_lengths(tape);
    string before = tape;
    tape += string(400, '0');
    Result r = trip(tape);
    trips++;
    if (r == LEFT_TABLE) left_table(before);
    if (r != TURNED) {
      tape = cells;
      continue;
    }
    tape.resize(tape.find_last_of('1') + 1);
    if (trips % 5 == 0) cut_into_walls(tape);
  }
  printf("walls of the run %zu, trips %ld, halts %ld, gaps %ld\n", walls.size(), trips, halts, gaps);
  while (time() < limit) {
    string t = walls[rng() % walls.size()];
    if (t.compare(0, 8, BLOCK) != 0) continue;
    t = "01101001" + repeat(BLOCK, 4) + t;
    for (int j = 3 + rng() % 3; j > 0; j--) {
      auto& next = by_left_block[greatest_rotation(t.substr(t.size() - 8))];
      if (next.empty() || !join(t, walls[next[rng() % next.size()]], 12 + rng() % 6)) break;
    }
    for (int k = 0; k < 150 && t.size() < 6000; k++) {
      string before = t;
      Result r = trip(t);
      trips++;
      if (r == LEFT_TABLE) left_table(before);
      if (r == LEFT_TABLE || r == NO_PATH) break;
      size_t first = t.find(BLOCK + BLOCK), j = first + 8;
      if (first < 60) {  // keep the first block short, the last one long
        while (j < t.size() && t[j] == t[j - 8]) j++;
        if (j - first > 8 * (KEEP + 6)) t.erase(first, (j - first - 8 * (KEEP + 3)) / 8 * 8);
      }
      size_t len = 8;
      while (len < t.size() && t[t.size() - 1 - len] == t[t.size() - 1 - len + 8]) len++;
      if (len < 24) break;
      if (len < 8 * KEEP) t += repeat(t.substr(t.size() - 8), KEEP - len / 8);
      if (k % 10 == 9) cut_into_walls(t);
    }
  }
  ofstream o(out);
  for (auto& w : walls) o << w << "\n";
  printf("walls %zu, trips %ld, halts %ld, gaps %ld\n", walls.size(), trips, halts, gaps);
}

void close_pieces(const char* walls_file, int k, double limit) {
  Timer time;
  const uint64_t mask = (1ull << k) - 1;
  unordered_map<uint64_t, int> id;
  vector<uint64_t> piece;
  vector<int> born;
  auto add = [&](uint64_t x, int round) {
    if (id.try_emplace(x, piece.size()).second) {
      piece.push_back(x);
      born.push_back(round);
    }
  };
  auto add_all = [&](const string& s, size_t from, size_t to, int round) {
    uint64_t x = 0;
    for (size_t j = 0; j < to; j++) {
      x = (x << 1 | (s[j] - '0')) & mask;
      if (j + 1 >= from + k) add(x, round);
    }
  };
  string blocks = repeat(BLOCK, 11);
  add_all(blocks.substr(blocks.size() - k), 0, k, 0);
  ifstream in(walls_file);
  for (string w; in >> w;) add_all(w, 0, w.size(), 0);
  printf("pieces of %d cells: %zu\n", k, piece.size());
  for (int round = 1; time() < limit && halts < 10; round++) {
    int n = piece.size();
    vector<array<int, 2>> after(n, {-1, -1}), before(n, {-1, -1});
    for (int i = 0; i < n; i++)
      for (int b = 0; b < 2; b++) {
        auto it = id.find((piece[i] << 1 | b) & mask);
        if (it == id.end()) continue;
        after[i][b] = it->second;
        before[it->second][piece[i] >> (k - 1) & 1] = i;
      }
    const int FAR = 1 << 30;
    auto distances = [&](const vector<array<int, 2>>& step) {
      vector<int> d(n, FAR);
      deque<int> q{0};
      d[0] = 0;
      while (!q.empty()) {
        int x = q.front();
        q.pop_front();
        for (int y : step[x])
          if (y >= 0 && d[y] == FAR) {
            d[y] = d[x] + 1;
            q.push_back(y);
          }
      }
      return d;
    };
    vector<int> from_block = distances(after), to_block = distances(before), fresh, usable;
    for (int i = 0; i < n; i++)
      if (from_block[i] < FAR && to_block[i] < FAR) {
        usable.push_back(i);
        if (born[i] >= round - 2) fresh.push_back(i);
      }
    // A random walk of `len` pieces from x, then the shortest way to a block.
    auto walk = [&](int x, int len, const vector<array<int, 2>>& step, const vector<int>& d) {
      string s;
      for (int j = 0; j < len || d[x] > 0; j++) {
        int o[2], m = 0;
        for (int y : step[x])
          if (y >= 0 && d[y] < FAR && (j < len || d[y] < d[x])) o[m++] = y;
        if (!m) break;
        s += char('0' + (piece[x] & 1));
        x = o[rng() % m];
      }
      return s + char('0' + (piece[x] & 1));
    };
    auto wall = [&](int x, int len) {
      string left = walk(x, rng() % len, before, from_block);
      left.pop_back();  // the block itself and x are written by the other parts
      reverse(left.begin(), left.end());
      if (!left.empty()) left.pop_back();
      return blocks + left + walk(x, rng() % len, after, to_block) + blocks;
    };
    for (int z = 0; z < 20000 && time() < limit && halts < 10; z++) {
      auto& pick = !fresh.empty() && rng() % 4 ? fresh : usable;
      string t = "01101001" + wall(pick[rng() % pick.size()], 120) +
                 wall(usable[rng() % usable.size()], 60);
      string start = t;
      Result r = trip(t);
      trips++;
      if (r == LEFT_TABLE) left_table(start);
      if (r == TURNED || r == PASSED) add_all(t, 40, t.size() - 20, round);
    }
    if (round < 6 || round % 10 == 0)
      printf("round %d: %d pieces, %zu new, trips %ld, halts %ld, gaps %ld\n", round, n,
             piece.size() - n, trips, halts, gaps);
    fflush(stdout);
  }
  printf("pieces %zu, trips %ld, halts %ld, gaps %ld\n", piece.size(), trips, halts, gaps);
}

int main(int argc, char** argv) {
  if (argc != 7) {
    fprintf(stderr, "see the head of pieces.cpp\n");
    return 1;
  }
  read_table(argv[2]);
  rng.seed(atol(argv[6]));
  if (!strcmp(argv[1], "walls"))
    collect_walls(argv[3], argv[4], atof(argv[5]));
  else
    close_pieces(argv[3], atoi(argv[4]), atof(argv[5]));
}
