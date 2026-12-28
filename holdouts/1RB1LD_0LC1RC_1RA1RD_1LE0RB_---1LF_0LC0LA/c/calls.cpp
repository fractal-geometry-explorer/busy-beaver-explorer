// The machine as a game on run lengths, seen from a fresh double zero (README: "Double zeros as walls").
//
// Left half: runs of ones, each closed by one 0; the last run, the tail, touches the head. Right half: runs of ones.
// A call starts just after a double zero was written: the head is about to sweep the right half, and the tape to its left
// reads ... 0 0 1 0. It returns when the tail stands directly on that wall with fewer than four ones. It is unsafe
// when a tail of four ones stands on the wall, or when the machine halts inside.
//
// ./calls check LISTS SEED        play random lists and find every position of the game, in order, in a run of the machine
// ./calls all FIRST SHORTEST N    call every list of at most N cells: first run FIRST, then odd runs >= SHORTEST, last run even;
//                                 counts the calls that reach the first stage of danger (a double zero over the first run)
// ./calls random SECONDS SEED     from random lists, what stands to the right whenever a tail of four ones meets a 0
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <functional>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;

static const char *TABLE[6] = {"1RB1LD", "0LC1RC", "1RA1RD", "1LE0RB", "---1LF", "0LC0LA"};

enum Outcome { RETURNED, UNSAFE, HALTED, UNFINISHED };
struct Game {
  vector<int> left;   // closed runs above the wall, then the tail
  vector<int> right;  // farthest run first
  bool sweep = true;  // the head is about to sweep the nearest right run; otherwise it stands at the gap after the tail
  bool stage = false; // a double zero was written over the first run

  explicit Game(const vector<int> &list) : left{0}, right(list.rbegin(), list.rend()) { grow(2); }
  void grow(int n) { if (right.empty()) right.push_back(n); else right.back() += n; }

  bool over(Outcome &o) const {
    if (sweep) return false;
    int tail = left.back();
    if (tail == 0) { o = HALTED; return true; }
    if (left.size() == 1 && tail <= 4) { o = tail == 4 ? UNSAFE : RETURNED; return true; }
    if (left.size() == 2 && tail == 1 && left[0] == 0) { o = UNSAFE; return true; }
    return false;
  }
  void move() {
    if (sweep) {
      int run = right.back();
      right.pop_back();
      bool last = right.empty();
      for (; run > 3; run -= 3) { left.back() += 2; left.push_back(0); }
      if (run == 3) { left.back() += 4; sweep = !last; }
      else if (run == 2) { left.back() += 2; sweep = false; }
      else if (last) { left.back() += 3; sweep = false; }
      else { left.back() += 1; left.push_back(0); }
      return;
    }
    int tail = left.back();
    if (tail >= 4) {
      if (tail == 4 && left.size() == 2) stage = true;
      left.back() -= 4;
      left.push_back(1); left.push_back(0);
      grow(2); sweep = true;
    } else if (tail == 1 && left[left.size() - 2] == 0) {
      left.pop_back(); left.pop_back();
      left.back() += 2;
      grow(2); sweep = true;
    } else {
      left.pop_back();
      grow(2);
      if (tail == 2) left.back()++;
      if (tail == 3) right.push_back(1);
    }
  }
  Outcome play(long moves, const function<void(const Game &)> &see = nullptr) {
    Outcome o = UNFINISHED;
    for (long i = 0; i < moves; i++) {
      if (see) see(*this);
      if (over(o)) return o;
      move();
    }
    return UNFINISHED;
  }
};

// The tape of a game position behind the wall 111 0 0 1 0; `head` is the cell of the head.
static string cells(const Game &g, size_t &head, char &state) {
  string t = "1110010";
  for (size_t i = 0; i < g.left.size(); i++) t += string(g.left[i], '1') + (i + 1 < g.left.size() ? "0" : "");
  state = g.sweep ? 'B' : 'D';
  head = t.size();
  if (!g.sweep) t += '0';
  for (size_t i = g.right.size(); i-- > 0;) t += string(g.right[i], '1') + "0";
  while (!t.empty() && t.back() == '0' && t.size() > head + 1) t.pop_back();
  return t;
}

static bool in_run(const Game &start) {
  size_t h;
  char s;
  string tape = cells(start, h, s);
  long steps = 0;
  bool good = true;
  Game g = start;
  g.play(20000, [&](const Game &now) {
    size_t head;
    char state;
    string want = cells(now, head, state);
    for (long limit = steps + 1000000; good; steps++) {
      if (tape.size() < want.size()) tape.resize(want.size(), '0');
      if (h == head && s == state && !tape.compare(0, want.size(), want) &&
          tape.find('1', want.size()) == string::npos) return;
      const char *rule = TABLE[s - 'A'] + 3 * (tape[h] - '0');
      if (rule[0] == '-' || steps > limit || (h == 0 && rule[1] == 'L')) { good = false; return; }
      tape[h] = rule[0]; s = rule[2];
      h += rule[1] == 'R' ? 1 : -1;
      if (h >= tape.size()) tape.push_back('0');
    }
  });
  return good;
}

int main(int argc, char **argv) {
  if (argc == 4 && !strcmp(argv[1], "check")) {
    mt19937 rng(atoi(argv[3]));
    int bad = 0, lists = atoi(argv[2]);
    for (int i = 0; i < lists; i++) {
      vector<int> list;
      for (int k = rng() % 9; k > 0; k--) list.push_back(3 + 2 * (rng() % 7));
      list.push_back(2 + 2 * (rng() % 9));
      if (!in_run(Game(list))) bad++;
    }
    printf("%d lists, %d differ from the machine\n", lists, bad);
    return bad != 0;
  }
  if (argc == 5 && !strcmp(argv[1], "all")) {
    int shortest = atoi(argv[3]), size = atoi(argv[4]);
    long calls = 0, stage = 0, count[4] = {0, 0, 0, 0};
    vector<int> list = {atoi(argv[2])};
    function<void(int)> rest = [&](int room) {
      for (int last = 2; last <= room; last += 2) {
        list.push_back(last);
        Game g(list);
        count[g.play(100000000)]++; calls++; stage += g.stage;
        list.pop_back();
      }
      for (int run = shortest; run + 2 <= room; run += 2) { list.push_back(run); rest(room - run); list.pop_back(); }
    };
    rest(size - list[0]);
    printf("%ld calls: %ld returned, %ld unsafe, %ld halted, %ld unfinished; %ld wrote a double zero over the first run\n",
           calls, count[RETURNED], count[UNSAFE], count[HALTED], count[UNFINISHED], stage);
    return 0;
  }
  if (argc == 4 && !strcmp(argv[1], "random")) {
    mt19937 rng(atoi(argv[3]));
    const clock_t end = clock() + atol(argv[2]) * CLOCKS_PER_SEC;
    map<int, long> next;
    long lists = 0, count[4] = {0, 0, 0, 0};
    for (; clock() < end; lists++) {
      vector<int> list;
      for (int k = rng() % 30; k > 0; k--) list.push_back(5 + 2 * (rng() % (rng() % 3 ? 4 : 9)));
      list.push_back(2 + 2 * (rng() % 9));
      count[Game(list).play(2000000, [&](const Game &g) {
        if (!g.sweep && g.left.size() > 1 && g.left.back() == 4) next[g.right.empty() ? 0 : g.right.back()]++;
      })]++;
    }
    printf("%ld lists: %ld returned, %ld unsafe, %ld halted, %ld unfinished\nnext run on the right at a new double zero:", lists,
           count[RETURNED], count[UNSAFE], count[HALTED], count[UNFINISHED]);
    for (auto &p : next) printf(" %d x%ld", p.first, p.second);
    puts("");
    return 0;
  }
  return fprintf(stderr, "usage: calls check LISTS SEED | all FIRST SHORTEST N | random SECONDS SEED\n"), 2;
}
