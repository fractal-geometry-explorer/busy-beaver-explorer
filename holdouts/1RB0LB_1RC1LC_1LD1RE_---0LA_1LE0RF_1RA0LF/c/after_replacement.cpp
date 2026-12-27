// What follows a replacement of the block at the left end (lean/LeftEnd.lean, visit_A), with a random field on the right.
//
// The run starts as the machine does right after such a trip: 1011111110 0, then N words 01100101 of the old block, then a field of the
// letters 01 and 10. It is followed until a new block of 6 words stands at the left end ("grown"), or the machine halts, or the head
// leaves the field ("edge"), or after 600,000 steps ("late"). The number of visits to the left end until then is counted.
// The field: with MODE 0 each letter repeats the last one with a probability drawn once per field (0.20 to 0.94); with MODE 1 every
// fourth field repeats one random word of at most 12 letters after a random start of at most 59 letters.
//
//     g++ -O2 -o after_replacement after_replacement.cpp && ./after_replacement MACHINE N FIELDS MODE SEED      (4e6 fields: 5 minutes)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
using namespace std;
typedef unsigned long long u64;

static u64 x;
static u64 rnd() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x * 2685821657736338717ULL; }
static unsigned char t[1 << 17];

int main(int argc, char **argv) {
  char table[37];
  int k = 0;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  int n = atoi(argv[2]), mode = atoi(argv[4]), start = 1000, length = 3500;
  long fields = atof(argv[3]), halts = 0, grown = 0, late = 0, edge = 0;
  x = strtoull(argv[5], 0, 10) * 0x9E3779B97F4A7C15ULL + 12345;
  map<int, long> visits;
  for (long r = 0; r < fields; r++) {
    string s = "10111111100";
    int words = n + rnd() % 8;
    for (int j = 0; j < words; j++) s += "01100101";
    s.resize(s.size() - 2 * (rnd() % 4));
    bool periodic = mode && rnd() % 4 == 0;
    int letter = rnd() & 1, repeat = 20 + rnd() % 75;
    string word;
    for (int j = rnd() % 12; j >= 0; j--) word += rnd() >> 63 ? "01" : "10";
    for (int j = rnd() % 60; j > 0; j--) s += rnd() >> 63 ? "01" : "10";
    while ((int)s.size() < length) {
      if (periodic) { s += word; continue; }
      if ((int)((rnd() >> 40) % 100) >= repeat) letter ^= 1;
      s += letter ? "10" : "01";
    }
    memset(t, 0, start);
    for (size_t i = 0; i < s.size(); i++) t[start + i] = s[i] - '0';
    memset(t + start + s.size(), 0, 3000);
    int p = start + 10, state = 0, low = start, ext = p, seen = 0;
    bool right = true;
    enum { LATE, HALT, GROWN, EDGE } end = LATE;
    for (long step = 0; step < 600000; step++) {
      const char *e = table + state * 6 + t[p] * 3;
      if (*e == '-') { end = HALT; break; }
      if (right) {
        if (p > ext) ext = p;
        else if (p < ext - 9) right = false, ext = p;
      } else {
        if (p < ext) ext = p;
        else if (p > ext + 9) {
          right = true;
          if (ext < low + 12) {
            seen++;
            if (!t[low + 10] && !memcmp(t + low + 10, t + low + 18, 40)) { end = GROWN; break; }
          }
          ext = p;
        }
      }
      t[p] = *e - '0';
      p += e[1] == 'R' ? 1 : -1;
      state = e[2] - 'A';
      if (p < low) low = p;
      if (p < 20 || p > start + length + 2900) { end = EDGE; break; }
    }
    if (end == HALT) {
      halts++;
      printf("halt after %d visits; old block of %d words, tape %s\n", seen, words, s.c_str());
    }
    if (end == GROWN) grown++, visits[seen]++;
    if (end == EDGE) edge++;
    if (end == LATE) late++;
  }
  printf("%ld fields: grown %ld, halt %ld, edge %ld, late %ld; visits until grown:", fields, grown, halts, edge, late);
  for (auto &v : visits) printf(" %d:%ld", v.first, v.second);
  puts("");
}
