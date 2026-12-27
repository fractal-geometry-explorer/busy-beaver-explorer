// Edge words of the excursions of 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---.
//
// An excursion starts with state A on a blank cell, blank to the right, any tape to the left. Its "edge moments" are
// those at which the head is about to read a left cell that this excursion has not read before. Nothing is known about
// that cell, so what happens next depends only on the state and on the tape right of the head: the EDGE WORD, without
// its trailing zeros. This program lists every edge word reachable through edge words of at most N cells (each one
// is continued with both values of the unread cell), and
//   1. reports a halt if one occurs;
//   2. checks the shape: the word is a list of blocks (01)^a separated by single 0s (after the overhang "1" in state C
//      and "0" in state E), no two adjacent blocks are empty, and the block before an empty one is at least 3;
//   3. counts classes of prefixes: two prefixes p of at most N-K cells are in one class when the same endings of at most
//      K cells complete them to a listed word. A count that stops growing with N is what a regular set would show.
// With a file name it also writes the automaton of these classes: c/edge_set.txt is the output for N = 52, K = 22.
// Its format: a line "states", then the numbers of the start states for B, C, E, then for every state its successors on
// 0 and on 1 (-1 = none) and whether a word may end there. c/edge_set.cpp tests that automaton.
// usage: edge_words N K [FILE]        (N = 44, K = 10 takes a few seconds; N = 52, K = 22 half a minute and 1 GB)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using std::string;
using u64 = unsigned long long;

static const char *TABLE = "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---";
static int writes[6][2], moves[6][2], next_state[6][2];

enum Outcome { ENDS, HALTS, EDGE };

// Runs from state s on cell p of the word t (blank after it) until the excursion ends, halts, or moves off the left end.
static Outcome run(string t, int p, int s, string &edge) {
  while (true) {
    if (p >= (int)t.size()) t.resize(p + 1, '0');
    if (s == 0 && t.find('1', p) == string::npos) return ENDS;
    int read = t[p] - '0';
    if (writes[s][read] < 0) return HALTS;
    t[p] = '0' + writes[s][read];
    p += moves[s][read];
    s = next_state[s][read];
    if (p < 0) {
      while (!t.empty() && t.back() == '0') t.pop_back();
      edge = char('A' + s) + t;
      return EDGE;
    }
  }
}

// The block list of an edge word, or false when it has another form.
static bool blocks(const string &word, std::vector<int> &list) {
  size_t i = 1;
  if (word[0] == 'C' && word[i++] != '1') return false;
  if (word[0] == 'E' && word[i++] != '0') return false;
  list.assign(1, 0);
  while (i < word.size()) {
    if (word[i] != '0' || i + 1 == word.size()) return false;
    if (word[i + 1] == '1') { list.back()++; i += 2; }
    else { list.push_back(0); i++; }
  }
  return true;
}

static u64 hash_of(const string &s) {
  u64 h = 1469598103934665603ULL;
  for (char c : s) h = (h ^ (unsigned char)c) * 1099511628211ULL;
  h ^= h >> 29;
  h *= 0xbf58476d1ce4e5b9ULL;
  return h ^ (h >> 32);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: edge_words N K [FILE]\n"); return 2; }
  const int N = atoi(argv[1]), K = atoi(argv[2]);
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *e = TABLE + 7 * s + 3 * b;
      writes[s][b] = e[0] == '-' ? -1 : e[0] - '0';
      moves[s][b] = e[1] == 'R' ? 1 : -1;
      next_state[s][b] = e[2] - 'A';
    }

  std::unordered_set<string> seen;
  std::vector<string> words;
  long ends = 0, too_long = 0;
  auto follow = [&](const string &tape, int s, int p) {
    string edge;
    Outcome o = run(tape, p, s, edge);
    if (o == HALTS) { printf("HALT from state %c on %s\n", 'A' + s, tape.c_str()); exit(1); }
    if (o == ENDS) ends++;
    else if ((int)edge.size() - 1 > N) too_long++;
    else if (seen.insert(edge).second) words.push_back(edge);
  };
  follow("1", 1, 1);  // A on blank writes 1 and moves right into B
  for (size_t i = 0; i < words.size(); i++) {
    string w = words[i];
    for (char cell : {'0', '1'}) follow(cell + w.substr(1), w[0] - 'A', 0);
  }
  printf("%zu edge words of at most %d cells; continuations: %ld end, %ld give a longer word, 0 halt\n",
         words.size(), N, ends, too_long);

  long other_form = 0, two_empty = 0, small_before_empty = 0;
  std::vector<int> list;
  for (const string &w : words) {
    if (!blocks(w, list)) { other_form++; if (other_form <= 5) printf("  other form: %s\n", w.c_str()); continue; }
    bool two = false, small = false;
    for (size_t i = 1; i < list.size(); i++)
      if (list[i] == 0) { two |= list[i - 1] == 0; small |= list[i - 1] < 3; }
    two_empty += two;
    small_before_empty += small;
  }
  printf("not a block list: %ld; two empty blocks in a row: %ld; block below 3 before an empty one: %ld\n",
         other_form, two_empty, small_before_empty);

  std::unordered_map<string, u64> endings;  // prefix -> sum of the hashes of its endings of at most K cells
  for (const string &w : words)
    for (size_t cut = std::max(1, (int)w.size() - K); cut <= w.size(); cut++)
      if ((int)cut - 1 <= N - K) endings[w.substr(0, cut)] += hash_of(w.substr(cut));
  auto before = [](const string &a, const string &b) { return a.size() != b.size() ? a.size() < b.size() : a < b; };
  std::map<u64, string> shortest;  // class -> its first prefix
  for (auto &e : endings) {
    auto r = shortest.emplace(e.second, e.first);
    if (before(e.first, r.first->second)) r.first->second = e.first;
  }
  std::vector<string> first;
  for (auto &c : shortest) first.push_back(c.second);
  std::sort(first.begin(), first.end(), before);
  const size_t last = first.back().size() - 1;
  printf("prefixes of at most %d cells: %zu, in %zu classes by endings of at most %d cells; every class has a prefix "
         "of at most %zu cells\n", N - K, endings.size(), shortest.size(), K, last);
  if (argc < 4) return 0;

  std::map<u64, int> number;
  for (size_t i = 0; i < first.size(); i++) number[endings[first[i]]] = i;
  auto state_of = [&](const string &prefix) {
    auto e = endings.find(prefix);
    return e == endings.end() ? -1 : number[e->second];
  };
  FILE *f = fopen(argv[3], "w");
  if (!f) { perror(argv[3]); return 2; }
  fprintf(f, "%zu\n%d %d %d\n", first.size(), state_of("B"), state_of("C"), state_of("E"));
  for (const string &p : first)
    fprintf(f, "%d %d %d\n", state_of(p + '0'), state_of(p + '1'), (int)seen.count(p));
  fclose(f);
}
