// Tests of the set of edge words in edge_set.txt, for 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---.
//
// An edge word is the state and the tape right of the head (without trailing zeros) at a moment when the head is about to
// read a left cell that the current excursion has not read before; see edge_words.cpp, which built edge_set.txt.
// CLOSED means: take any word of the set and either value of the unread cell, and run the machine until the next edge
// moment or the end of the excursion. It never halts, and the next edge word is in the set again. If that holds for
// every word of the set, no excursion halts, so none of the four machines with this table halts from blank tape.
// The 60-state set in edge_set.txt is NOT closed: the first words that lead out of it give words of 53 cells. The program
// counts such words and prints the first three.
//
// usage: edge_set FILE all N            every word of the set with at most N cells
//        edge_set FILE random COUNT MAXLEN SEED      COUNT random words with up to about MAXLEN cells
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using std::string;

static const char *TABLE = "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---";
static int writes[6][2], moves[6][2], next_state[6][2];
static std::vector<std::array<int, 2>> succ;
static std::vector<int> accepting;
static int start_of[6] = {-1, -1, -1, -1, -1, -1};
static long words = 0, ends = 0, leaving = 0, longest = 0;

static bool in_set(int s, const string &t, size_t n) {
  int q = start_of[s];
  for (size_t i = 0; i < n && q >= 0; i++) q = succ[q][t[i] - '0'];
  return q >= 0 && accepting[q];
}

// Both continuations of the edge word (s, w); a halt stops the program, a word outside the set is counted.
static void test(int s0, const string &w) {
  words++;
  for (char cell : {'0', '1'}) {
    string t = cell + w;
    int s = s0, p = 0;
    size_t top = t.size();  // everything from here on is blank
    long steps = 0;
    while (true) {
      if (p >= (int)t.size()) t.push_back('0');
      while (top > 0 && t[top - 1] == '0') top--;
      if (s == 0 && (int)top <= p) { ends++; break; }
      int read = t[p] - '0';
      if (writes[s][read] < 0) { printf("HALT: %c %s, cell %c\n", 'A' + s0, w.c_str(), cell); exit(1); }
      t[p] = '0' + writes[s][read];
      if (writes[s][read] && (int)top <= p) top = p + 1;
      p += moves[s][read];
      s = next_state[s][read];
      steps++;
      if (p < 0) {
        while (top > 0 && t[top - 1] == '0') top--;
        if (!in_set(s, t, top) && ++leaving <= 3)
          printf("leaves the set: %c %s, cell %c -> %c %s\n", 'A' + s0, w.c_str(), cell, 'A' + s, t.substr(0, top).c_str());
        break;
      }
    }
    if (steps > longest) longest = steps;
  }
}

static void all(int s, int q, string &w, int n) {
  if (accepting[q]) test(s, w);
  if ((int)w.size() == n) return;
  for (int b = 0; b < 2; b++)
    if (succ[q][b] >= 0) { w.push_back('0' + b); all(s, succ[q][b], w, n); w.pop_back(); }
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: edge_set FILE all N | edge_set FILE random COUNT MAXLEN SEED\n"); return 2; }
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *e = TABLE + 7 * s + 3 * b;
      writes[s][b] = e[0] == '-' ? -1 : e[0] - '0';
      moves[s][b] = e[1] == 'R' ? 1 : -1;
      next_state[s][b] = e[2] - 'A';
    }
  FILE *f = fopen(argv[1], "r");
  int n;
  if (!f || fscanf(f, "%d %d %d %d", &n, &start_of[1], &start_of[2], &start_of[4]) != 4) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
  succ.resize(n);
  accepting.resize(n);
  for (int i = 0; i < n; i++)
    if (fscanf(f, "%d %d %d", &succ[i][0], &succ[i][1], &accepting[i]) != 3) { fprintf(stderr, "short file\n"); return 2; }
  fclose(f);

  // Every excursion starts A 0 -> 1RB, B 0 -> 1LC, C 1 -> 0LB: its first edge word is state B with 01 to the right.
  if (!in_set(1, "01", 2)) { printf("the first edge word is not in the set\n"); return 1; }
  if (!strcmp(argv[2], "all")) {
    for (int s : {1, 2, 4}) { string w; all(s, start_of[s], w, atoi(argv[3])); }
  } else {
    if (argc < 6) { fprintf(stderr, "random needs COUNT MAXLEN SEED\n"); return 2; }
    std::mt19937_64 rng(atoll(argv[5]));
    const int states[3] = {1, 2, 4};
    for (long k = atol(argv[3]); k > 0; k--) {
      const int s = states[rng() % 3], len = 1 + rng() % atoi(argv[4]), bias = rng() % 100;
      int q = start_of[s];
      string w;
      while ((int)w.size() < len || !accepting[q]) {
        int b = succ[q][0] < 0 ? 1 : succ[q][1] < 0 ? 0 : (int)(rng() % 100) >= bias;
        w.push_back('0' + b);
        q = succ[q][b];
      }
      test(s, w);
    }
  }
  printf("%ld words of the set, both cells each: no halt; %ld continuations end the excursion, %ld leave the set; "
         "longest %ld steps\n", words, ends, leaving, longest);
}
