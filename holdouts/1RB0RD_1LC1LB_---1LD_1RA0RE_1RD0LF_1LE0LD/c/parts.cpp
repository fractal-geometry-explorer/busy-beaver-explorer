// parts STEP COUNT DIR: finds the places that cut the run from blank tape into parts for the Lean check (lean/Long.lean).
//
// The run goes over blocks of 16 cells with a table, visit by visit as in tools/lean/TM/BlockTable.lean.  Shortly after each multiple of
// STEP it compares 4096 places, 2^14 visits apart, and takes the one from which the head later goes back least, so that few blocks have to be
// written down.  DIR/<i>.txt gets, for place i = 1..COUNT: visits since the last place, steps, code, and the blocks left and right of the
// head, nearest first.  A file that exists is where a later start goes on.  Nothing here is trusted: Lean checks every part.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using std::vector;
typedef uint64_t u64;

const int K = 16;
const char *M = "1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
const size_t RING = 1 << 17;         // blocks kept
const u64 LOOK = 1ull << 27;         // visits watched after the last place compared
struct Entry { uint16_t w; uint8_t c, stop; uint32_t n; };
vector<Entry> table(size_t(16) << K);
struct Run { vector<uint16_t> t = vector<uint16_t>(RING); u64 pos = RING / 2, hi = pos, low = pos, n = 0, visits = 0; int c = 0; };
struct Place { u64 pos, hi, n, visits, low; int c; vector<uint16_t> t; };

void build() {
  for (int c = 0; c < 12; c++) for (int w = 0; w < 1 << K; w++) {
    int x = w, h = c & 1 ? K - 1 : 0, q = c >> 1; uint32_t n = 0; bool stop = false;
    while (h >= 0 && h < K && !stop) {
      const char *p = M + 7 * q + 3 * (x >> h & 1);
      if (p[0] == '-') { stop = true; break; }
      x = (x & ~(1 << h)) | (p[0] - '0') << h; h += p[1] == 'R' ? 1 : -1; q = p[2] - 'A';
      if (++n > 10000000) stop = true;
    }
    table[w << 4 | c] = {uint16_t(x), uint8_t(q << 1 | (h < 0)), stop, n};
  }
}

// f visits.  The right end `hi` is the first block never visited, counted as the list on the right in Lean.
void go(Run &r, u64 f) {
  u64 pos = r.pos, hi = r.hi, low = r.low, n = r.n; int c = r.c; uint16_t *t = r.t.data();
  for (; f; f--) {
    // moving right the head enters block pos, moving left block pos - 1
    u64 at = pos - (c & 1);
    if (at == hi) { hi++; t[at % RING] = 0; }
    if (at < low) { low = at; if (hi - low > RING - 8) { puts("window too small"); exit(1); } }
    const Entry &e = table[t[at % RING] << 4 | c];
    if (e.stop) { printf("the machine stops inside a block after step %llu\n", (unsigned long long)n); exit(1); }
    t[at % RING] = e.w; n += e.n; c = e.c; pos = at + !(c & 1); r.visits++;
  }
  r.pos = pos; r.hi = hi; r.low = low; r.n = n; r.c = c;
}

int main(int argc, char **argv) {
  if (argc != 4) { puts("usage: parts STEP COUNT DIR"); return 1; }
  u64 step = strtod(argv[1], nullptr); int count = atoi(argv[2]); std::string dir = argv[3];
  build();
  Run r;
  for (int i = 1; i <= count; i++) {
    std::string name = dir + "/" + std::to_string(i) + ".txt";
    if (FILE *f = fopen(name.c_str(), "r")) {
      unsigned long long v, n; size_t a, b; int c; unsigned x;
      if (fscanf(f, "%llu %llu %d %zu %zu", &v, &n, &c, &a, &b) != 5) return 1;
      r = Run(); r.c = c; r.n = n;
      for (size_t j = 0; j < a; j++) { if (fscanf(f, "%x", &x) != 1) return 1; r.t[(r.pos - 1 - j) % RING] = x; }
      for (size_t j = 0; j < b; j++) { if (fscanf(f, "%x", &x) != 1) return 1; r.t[(r.pos + j) % RING] = x; }
      r.hi = r.pos + b; r.low = r.pos; r.visits = 0; fclose(f); continue;
    }
    while (r.n < step * i) { r.low = r.pos; go(r, 1 << 16); }
    vector<Place> ps;
    for (int j = 0; j < 4096; j++) {
      if (j) { r.low = r.pos; go(r, 1 << 14); ps.back().low = r.low; }
      Place p{r.pos, r.hi, r.n, r.visits, r.pos, r.c, {}};
      for (u64 b = r.pos - 4096; b < r.hi; b++) p.t.push_back(r.t[b % RING]);
      ps.push_back(p);
    }
    Run s = r; s.low = s.pos; go(s, LOOK); ps.back().low = s.low;
    size_t best = 0; u64 size = ~0ull, low = ~0ull;
    for (size_t j = ps.size(); j--;) {
      if (ps[j].low < low) low = ps[j].low;
      u64 z = low < ps[j].pos ? ps[j].hi - low : ps[j].hi - ps[j].pos;
      if (z < size && ps[j].pos - low <= 4096) { size = z; best = j; ps[j].low = low; }
    }
    if (size == ~0ull) { puts("no place found"); return 1; }
    const Place &p = ps[best];
    FILE *f = fopen((name + ".tmp").c_str(), "w");
    u64 a = p.pos - p.low;
    fprintf(f, "%llu %llu %d %llu %llu\n", (unsigned long long)p.visits, (unsigned long long)p.n, p.c, (unsigned long long)a, (unsigned long long)(p.hi - p.pos));
    for (u64 j = 0; j < a; j++) fprintf(f, "%x ", p.t[4096 - 1 - j]);
    for (u64 j = 0; j < p.hi - p.pos; j++) fprintf(f, "%x ", p.t[4096 + j]);
    fclose(f); rename((name + ".tmp").c_str(), name.c_str());
    printf("part %d: step %llu, %llu blocks\n", i, (unsigned long long)p.n, (unsigned long long)size); fflush(stdout);
    i--;  // go on from the file just written
  }
}
