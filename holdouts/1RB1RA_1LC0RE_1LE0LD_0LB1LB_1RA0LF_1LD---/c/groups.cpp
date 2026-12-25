// Which lists of plain groups 1^a 01 (a >= 2, separated by 00) can the trips of
// 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD--- make? Experiments, no proofs.
//
//   g++ -O3 -std=c++17 -o groups groups.cpp
//   ./groups close K MEMORY SECONDS SEED
//   ./groups aim WALLS.txt SECONDS SEED          (WALLS.txt: from "pieces walls")
//   ./groups refine K SECONDS SEED [BAD.txt]     (BAD.txt: read at the start, rewritten at the end)
//   ./groups tails SECONDS SEED LIST...          (each list is one argument, as in "2 2 3 2")
//
// close: collects, for each context, the groups that may follow it. The context is the last K-1
//        groups; if MEMORY >= 0 it is everything since the last "2 2" or "a 2" with a = 1 mod 4,
//        as long as only 6s and 2s and at most MEMORY more groups came after it. Random lists
//        that obey the collection are run for 40 trips; whenever every group but the last is
//        plain, the list is added to the collection. Runs of 1s longer than 17 count mod 8.
// aim:   joins walls of the collection with blocks of 12 to 19 words between them, prefers walls
//        close to a known halting list, runs 150 trips and adds new walls of that kind.
// refine: as close, with the memory chosen by the halts. When a list halts, or makes a known bad
//        list, it is cut to a bad ending: as short as it can be while it still does so with six
//        random plain lists in front. From then on everything since the start of a bad ending is
//        remembered while it agrees with that ending, and the collection starts anew. 6s right
//        behind "2 2" are skipped, since bad endings come with any number of them.
// tails: halts of "4 4 4 ... LIST 4^k ENDING" for random endings and several k.
// All tapes are run cell by cell with the machine's own table, so every halt is a real one.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

using List = vector<int>;
struct ListHash {
  size_t operator()(const List& v) const {
    size_t h = 7;
    for (int a : v) h = h * 1000003 + a;
    return h;
  }
};

const char* TABLE[12] = {"1RB", "1RA", "1LC", "0RE", "1LE", "0LD",
                         "0LB", "1LB", "1RA", "0LF", "1LD", "---"};
const int E_STATE = 4, HALT = 11, ORIGIN = 300000, SIZE = 400000;
vector<char> tape(SIZE, 0);
int leftmost, rightmost;
mt19937 rng;

double now() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}

template <class T>
const T& any(const vector<T>& v) {
  return v[rng() % v.size()];
}

void load(const string& cells) {
  fill(tape.begin() + leftmost - 2, tape.begin() + rightmost + 2, 0);
  leftmost = ORIGIN;
  rightmost = ORIGIN + cells.size() - 1;
  for (size_t i = 0; i < cells.size(); i++) tape[ORIGIN + i] = cells[i] - '0';
}

// Runs trips and calls at_trip(number) after each; it returns false to stop.
// Returns the number of whole trips before a halt, or -1 without a halt.
template <class F>
long run(long max_steps, F at_trip) {
  int head = leftmost, state = E_STATE;
  long trips = 0;
  for (long step = 0; step < max_steps; step++) {
    int rule = state * 2 + tape[head];
    if (rule == HALT) return trips;
    tape[head] = TABLE[rule][0] - '0';
    head += TABLE[rule][1] == 'R' ? 1 : -1;
    state = TABLE[rule][2] - 'A';
    rightmost = max(rightmost, head);
    if (head < leftmost) {
      leftmost = head;
      if (state == E_STATE && !at_trip(++trips)) return -1;
      if (leftmost < 10) return -1;
    }
    if (rightmost > SIZE - 100) return -1;
  }
  return -1;
}

// The groups of the tape, as strings such as 111101.
vector<string> groups_on_tape() {
  vector<string> out;
  int end = rightmost;
  while (end > leftmost && !tape[end]) end--;
  for (int i = leftmost + 1; i <= end; i += 2) {
    string g;
    while (i <= end && (tape[i] || tape[i + 1])) g += char('0' + tape[i++]);
    out.push_back(g);
  }
  return out;
}

int ones(const string& g) { return min(g.find('0'), g.size()); }
int plain(const string& g) {  // a for 1^a 01 with a >= 2, else 0
  int a = ones(g);
  return a >= 2 && g.substr(a) == "01" ? a : 0;
}

// ---- close ----------------------------------------------------------------

const int BEGIN = 0, END = 1;
vector<string> name;
unordered_map<string, int> id_of;
int id(string g) {
  int a = ones(g);
  if (a > 17) g = g.substr(a - (10 + (a - 10) % 8));
  auto it = id_of.emplace(g, name.size());
  if (it.second) name.push_back(g);
  return it.first->second;
}
int value(int t) { return t <= END ? 0 : plain(name[t]); }

int width, memory;
bool marker(int a, int b) { return value(b) == 2 && (value(a) == 2 || value(a) % 4 == 1); }

unordered_set<List, ListHash> beginnings;  // of the bad endings; only used by refine
size_t longest = 0;

List skip_sixes(const List& h) {
  List out;
  for (int t : h) {
    int n = out.size();
    if (value(t) == 6 && n >= 2 && value(out[n - 1]) == 2 && value(out[n - 2]) == 2) continue;
    out.push_back(t);
  }
  return out;
}

List refined_context(const List& h) {
  for (int k = min(h.size(), longest); k >= width; k--) {
    List c(h.end() - k, h.end());
    if (beginnings.count(c)) return c;
  }
  return List(h.end() - min(int(h.size()), width - 1), h.end());
}

bool refining = false;
List context(const List& h) {
  if (refining) return refined_context(skip_sixes(h));
  int n = h.size(), keep = min(n, width - 1);
  for (int i = n - 2; memory >= 0 && i >= max(0, n - 14); i--)
    if (marker(h[i], h[i + 1])) {
      int j = i + 2;
      while (j < n && (value(h[j]) == 6 || value(h[j]) == 2)) j++;
      if (n - j <= memory) keep = max(keep, n - i);
      break;
    }
  return List(h.end() - keep, h.end());
}

struct Context {
  int round;       // rounds of adding lists before it first appeared
  bool aimed;      // contains 2 2, or is the beginning of a bad ending
  List path;       // one list that ends in it
  List next;       // groups that may follow
  vector<pair<List, int>> before;
};
unordered_map<List, Context, ListHash> contexts;
vector<List> order;
long links = 0;

void add_context(const List& c, int round, const List& path) {
  if (contexts.count(c)) return;
  bool aimed = refining && int(c.size()) >= width;
  for (size_t i = 0; i + 1 < c.size(); i++) aimed |= value(c[i]) == 2 && value(c[i + 1]) == 2;
  contexts[c] = {round, aimed, path, {}, {}};
  order.push_back(c);
}

void add_list(const List& full, int round) {
  List h{full[0]}, c = context(h);
  add_context(c, round, h);
  for (size_t i = 1; i < full.size(); i++) {
    h.push_back(full[i]);
    List d = context(h);
    if (full[i] != END) add_context(d, round, h);
    List& next = contexts[c].next;
    if (find(next.begin(), next.end(), full[i]) == next.end()) {
      next.push_back(full[i]);
      links++;
      if (full[i] != END) contexts[d].before.push_back({c, full[i]});
    }
    if (full[i] != END && h.size() < 40 && rng() % 8 == 0) contexts[d].path = h;
    c = d;
  }
}

int short_one(const List& v) {  // a random group, short ones more often
  int best = any(v);
  if (rng() % 3 == 0) return best;
  for (int i = 0; i < 3; i++) {
    int t = any(v);
    if (name[t].size() < name[best].size()) best = t;
  }
  return best;
}

List random_list(List c) {
  List behind;
  for (int levels = 2 + rng() % 6; levels-- && contexts[c].before.size();) {
    auto step = any(contexts[c].before);
    behind.push_back(step.second);
    c = step.first;
  }
  List out = contexts[c].path;
  out.insert(out.end(), behind.rbegin(), behind.rend());
  for (int added = 0; out.back() != END; added++) {
    const List& next = contexts[context(out)].next;
    if (next.empty() || added > 40) return {};
    bool stop = added > 4 && find(next.begin(), next.end(), END) != next.end();
    out.push_back(stop ? END : short_one(next));
  }
  return out;
}

void close(double seconds) {
  id("^");
  id("$");
  long trips = 0, halts = 0, lists = 0;
  auto harvest = [&](int round) {
    trips++;
    List full{BEGIN};
    auto gs = groups_on_tape();
    for (size_t i = 0; i < gs.size(); i++) {
      if (i + 1 < gs.size() && !plain(gs[i])) return;
      full.push_back(id(gs[i]));
    }
    full.push_back(END);
    add_list(full, round);
  };
  load("0");
  run(4000000000L, [&](long t) { harvest(0); return t < 3000; });
  printf("contexts from the run: %zu\n", order.size());
  size_t untested = 0;
  for (double stop = now() + seconds; now() < stop; lists++) {
    List c;
    if (untested < order.size() && rng() % 2) {
      c = order[untested++];
    } else {
      c = any(order);
      if (rng() % 4)
        for (int i = 0; i < 300 && !contexts[c].aimed; i++) c = any(order);
    }
    int round = contexts[c].round;
    List full = random_list(c);
    if (full.empty()) continue;
    string cells = "0", text;
    for (int t : full) {
      if (t <= END) continue;
      string g = name[t];
      if (ones(g) >= 10) g = string(8 * (rng() % 3), '1') + g;
      cells += g + "00";
      text += " " + to_string(ones(g)) + (plain(g) ? "" : "[" + g.substr(ones(g)) + "]");
    }
    load(cells);
    long at = run(3000000, [&](long t) {
      harvest(round + 1);
      return t < 40 && rightmost - leftmost < 8000;
    });
    if (at >= 0) {
      halts++;
      printf("HALT, round %d, after %ld trips:%s\n", round, at, text.c_str());
    }
  }
  printf("contexts %zu, links %ld, lists %ld, trips %ld, halts %ld\n", order.size(), links, lists,
         trips, halts);
}

// ---- refine ---------------------------------------------------------------

List list_on_tape() {  // empty unless every group but the last is plain
  List full{BEGIN};
  auto gs = groups_on_tape();
  for (size_t i = 0; i < gs.size(); i++) {
    if (i + 1 < gs.size() && !plain(gs[i])) return {};
    full.push_back(id(gs[i]));
  }
  full.push_back(END);
  return full;
}

string cells_of(const List& full) {
  string cells = "0";
  for (int t : full) {
    if (t <= END) continue;
    if (ones(name[t]) >= 10) cells += string(8 * (rng() % 2), '1');
    cells += name[t] + "00";
  }
  return cells;
}

string text_of(const List& l) {
  string s;
  for (int t : l) {
    if (t <= END) {
      s += " " + name[t];
    } else {
      s += " " + to_string(ones(name[t]));
      if (!plain(name[t])) s += "[" + name[t].substr(ones(name[t])) + "]";
    }
  }
  return s;
}

List list_of(const string& text) {
  istringstream words(text);
  List l;
  for (string w; words >> w;) {
    size_t b = w.find('[');
    if (w == "^" || w == "$") l.push_back(w == "^" ? BEGIN : END);
    else l.push_back(id(string(stoi(w), '1') + (b == string::npos ? "01" : w.substr(b + 1, w.size() - b - 2))));
  }
  return l;
}

int number(int a) { return id(string(a, '1') + "01"); }

vector<List> bad;
void add_bad(const List& ending) {
  List b = skip_sixes(ending);
  if (find(bad.begin(), bad.end(), b) != bad.end()) return;
  bad.push_back(b);
  for (size_t k = 1; k < b.size(); k++) beginnings.insert(List(b.begin(), b.begin() + k));
  longest = max(longest, b.size());
}

bool has_bad(const List& full) {
  List f = skip_sixes(full);
  for (auto& b : bad)
    if (search(f.begin(), f.end(), b.begin(), b.end()) != f.end()) return true;
  return false;
}

// Does the list halt or make a bad ending within n trips? Otherwise learn(list) is called.
template <class F>
bool goes_bad(const List& full, int n, F learn) {
  bool hit = false;
  load(cells_of(full));
  long at = run(4000000, [&](long t) {
    List now_there = list_on_tape();
    if (!now_there.empty()) {
      hit = has_bad(now_there);
      if (!hit) learn(now_there);
    }
    return !hit && t < n && rightmost - leftmost < 12000;
  });
  return hit || at >= 0;
}

List shortest_ending(const List& full) {
  for (int i = full.size() - 2; i >= 1; i--) {
    bool ok = true;
    for (int r = 0; r < 6 && ok; r++) {
      List x{BEGIN, number(2)};
      x.insert(x.end(), 8 + rng() % 4, number(4));
      for (int k = rng() % 4; k--;) x.push_back(number(3 + rng() % 13));
      x.insert(x.end(), full.begin() + i, full.end());
      ok = goes_bad(x, 60, [](const List&) {});
    }
    if (ok) return List(full.begin() + i, full.end());
  }
  return full;
}

void refine(double seconds, const char* file) {
  refining = true;
  id("^");
  id("$");
  if (file) {
    ifstream in(file);
    for (string line; getline(in, line);)
      if (!line.empty()) add_bad(list_of(line));
  }
  double stop = now() + seconds;
  for (int turn = 1; now() < stop; turn++) {
    contexts.clear();
    order.clear();
    links = 0;
    bool from_run = false;
    load("0");
    run(4000000000L, [&](long t) {
      List l = list_on_tape();
      if (!l.empty()) from_run |= has_bad(l), add_list(l, 0);
      return t < 3000;
    });
    if (from_run) {
      puts("the run itself makes a bad ending");
      break;
    }
    size_t untested = 0;
    long lists = 0;
    List found;
    int round = 0;
    for (; found.empty() && now() < stop; lists++) {
      List c;
      if (untested < order.size() && rng() % 2) {
        c = order[untested++];
      } else {
        c = any(order);
        if (rng() % 4)
          for (int i = 0; i < 300 && !contexts[c].aimed; i++) c = any(order);
      }
      round = contexts[c].round;
      List full = random_list(c);
      if (full.empty()) continue;
      if (goes_bad(full, rng() % 4 ? 12 : 40, [&](const List& l) { add_list(l, round + 1); })) found = full;
    }
    printf("turn %d: contexts %zu, links %ld, lists %ld", turn, order.size(), links, lists);
    if (found.empty()) {
      puts(", nothing bad");
    } else {
      List b = shortest_ending(found);
      printf(", bad in round %d:%s\n", round, text_of(b).c_str());
      add_bad(b);
    }
  }
  printf("bad endings %zu, longest %zu\n", bad.size(), longest);
  if (file) {
    ofstream out(file);
    for (auto& b : bad) out << text_of(b) << "\n";
  }
}

// ---- tails ----------------------------------------------------------------

void tails(double seconds, vector<List> fronts) {
  const vector<int> gaps{0, 1, 2, 4, 12};
  vector<string> last{"1", "11111", "111111", "1111111", "11111111", "111101101", "11111101101"};
  vector<vector<array<long, 2>>> count(fronts.size(), vector<array<long, 2>>(gaps.size()));
  for (double stop = now() + seconds; now() < stop;) {
    int f = rng() % fronts.size(), g = rng() % gaps.size();
    List l{2};
    l.insert(l.end(), 9, 4);
    l.insert(l.end(), fronts[f].begin(), fronts[f].end());
    l.insert(l.end(), gaps[g], 4);
    for (int k = rng() % 6; k--;) l.push_back(2 + rng() % (rng() % 2 ? 7 : 16));
    string cells = "0";
    for (int a : l) cells += string(a, '1') + "0100";
    load(cells + any(last));
    count[f][g][0]++;
    count[f][g][1] += run(2000000, [&](long t) { return t < 60; }) >= 0;
  }
  puts("halts / tapes for 0, 1, 2, 4, 12 fours in between");
  for (size_t f = 0; f < fronts.size(); f++) {
    for (auto& c : count[f]) printf("%5ld/%-6ld", c[1], c[0]);
    for (int a : fronts[f]) printf(" %d", a);
    puts("");
  }
}

// ---- aim ------------------------------------------------------------------

// How close a wall looks to a halting list: 2 2 6..6 or a 2 6..6 (a = 1 mod 4), then a small group.
int closeness(const List& w) {
  double best = 0;
  int n = w.size();
  for (int i = 0; i + 1 < n; i++) {
    int j = i + 2;
    while (j < n && w[j] == 6) j++;
    int sixes = j - i - 2;
    bool small = j < n && w[j] <= 5;
    if (w[i] == 2 && w[i + 1] == 2) best = max(best, 3.0 + 2 * sixes + 3 * small);
    if (w[i] % 4 == 1 && w[i + 1] == 2) best = max(best, 0.3 + 1.5 * sixes + 2 * (small && sixes));
  }
  return min(9, int(best));
}

// Calls use(wall) for each stretch of plain groups between two blocks of at least 6 words.
template <class F>
void plain_walls(const vector<string>& gs, F use) {
  const int BLOCK = 6;
  int fours = 0;
  bool open = false;  // a block has ended and only plain groups followed
  List wall;
  for (auto& g : gs) {
    int a = plain(g);
    if (!a) {
      open = false;
      fours = 0;
    } else if (a == 4) {
      if (open) wall.push_back(4);
      if (++fours == BLOCK) {
        if (open && wall.size() > size_t(BLOCK)) use(List(wall.begin(), wall.end() - BLOCK));
        wall.clear();
        open = true;
      }
      if (fours >= BLOCK) wall.clear();
    } else {
      fours = 0;
      if (open) wall.push_back(a);
    }
  }
}

void aim(const char* file, double seconds) {
  vector<List> walls;
  map<int, vector<List>> close_ones;
  unordered_set<List, ListHash> have;
  auto keep = [&](const List& w) {
    int c = closeness(w);
    if (w.size() <= 60 && c >= 1 && have.insert(w).second) close_ones[c].push_back(w);
  };
  ifstream in(file);
  for (string line; in >> line;) {
    size_t block = line.find("11110100");  // the walls start inside a block, in any phase
    if (block == string::npos) continue;
    rightmost = max(rightmost, leftmost + 1);
    load("0" + line.substr(block));
    plain_walls(groups_on_tape(), [&](const List& w) {
      if (w.size() <= 60) walls.push_back(w);
      keep(w);
    });
  }
  size_t before = have.size();
  if (!before) {
    puts("no wall to aim at");
    return;
  }
  long trips = 0, halts = 0, joins = 0;
  for (double stop = now() + seconds; now() < stop; joins++) {
    auto it = next(close_ones.begin(), rng() % close_ones.size());
    List l(5 + rng() % 4, 4);
    for (int part = 0, parts = 2 + rng() % 2; part < parts; part++) {
      const List& w = part == 0 || rng() % 4 == 0 ? any(it->second) : any(walls);
      l.insert(l.end(), w.begin(), w.end());
      l.insert(l.end(), 12 + rng() % 8, 4);
    }
    string cells = "0";
    for (int a : l) cells += string(a, '1') + "0100";
    if (cells.size() > 9000) continue;
    load(cells + "11111");
    long at = run(20000000, [&](long t) {
      trips++;
      if (t % 6 == 0) plain_walls(groups_on_tape(), keep);
      return t < 150;
    });
    if (at >= 0) {
      halts++;
      printf("HALT after %ld trips:", at);
      for (int a : l) printf(" %d", a);
      puts("");
    }
  }
  printf("walls %zu, joins %ld, trips %ld, halts %ld, close walls %zu to %zu\n", walls.size(), joins,
         trips, halts, before, have.size());
  // What follows 2 2 6..6 in these walls.
  map<int, map<int, long>> after;
  for (auto& c : close_ones)
    for (const List& w : c.second)
      for (size_t i = 0; i + 1 < w.size(); i++)
        if (w[i] == 2 && w[i + 1] == 2) {
          size_t j = i + 2;
          while (j < w.size() && w[j] == 6) j++;
          after[j - i - 2][j < w.size() ? w[j] : 4]++;
        }
  for (auto& row : after) {
    printf("2 2, then %d times 6, then:", row.first);
    for (auto& x : row.second) printf(" %d (%ld)", x.first, x.second);
    puts("");
  }
}

int main(int argc, char** argv) {
  leftmost = rightmost = ORIGIN;
  if (argc == 6 && !strcmp(argv[1], "close")) {
    width = atoi(argv[2]);
    memory = atoi(argv[3]);
    rng.seed(atoi(argv[5]));
    close(atof(argv[4]));
  } else if (argc == 5 && !strcmp(argv[1], "aim")) {
    rng.seed(atoi(argv[4]));
    aim(argv[2], atof(argv[3]));
  } else if (argc >= 5 && !strcmp(argv[1], "refine")) {
    width = atoi(argv[2]);
    rng.seed(atoi(argv[4]));
    refine(atof(argv[3]), argc > 5 ? argv[5] : nullptr);
  } else if (argc >= 5 && !strcmp(argv[1], "tails")) {
    rng.seed(atoi(argv[3]));
    vector<List> fronts;
    for (int i = 4; i < argc; i++) {
      istringstream in(argv[i]);
      fronts.emplace_back();
      for (int a; in >> a;) fronts.back().push_back(a);
    }
    tails(atof(argv[2]), fronts);
  } else {
    puts("groups close | aim | refine | tails, see the top of groups.cpp");
    return 1;
  }
}
