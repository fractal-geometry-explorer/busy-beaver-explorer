// Follow the two tables of py/steppairs.py from near-equal position to near-equal position on the real tape, and stop
// at the first event.
//
// usage: python3 -B py/steppairs.py --dump > moves.txt
//        g++ -O2 -o steppairs engine/steppairs.cpp && ./steppairs moves.txt START STEPS      (START 0, 1 or 2)
//
// The common part of the two tapes is kept as two stacks.  A move takes the cells it looks at off the stacks and puts
// the new ones on; the stacks are blank below.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

struct Move {
  bool event = false;
  int w = 0, h = 0, to = 0;
  std::string l, r;  // cells put on the stacks, farthest first
};

struct Stack {
  std::vector<char> cells = std::vector<char>(64, 0);
  int pop() {
    if (cells.size() == 1) return 0;
    int c = cells.back();
    cells.pop_back();
    return c;
  }
  void push(const std::string& s) { for (char c : s) cells.push_back(c - '0'); }
};

std::string far_first(std::string s) { return s == "." ? "" : std::string(s.rbegin(), s.rend()); }

int main(int argc, char** argv) {
  if (argc < 4) return 1;
  std::ifstream in(argv[1]);
  int start = atoi(argv[2]);
  long limit = (long)atof(argv[3]);
  struct Leaf { std::string l, r; Move m; };
  std::map<int, std::vector<Leaf>> leaves;
  Stack left, right;
  long w = 0, h = 0, moves = 0;
  int at = 0, seen = 0;
  for (std::string line; std::getline(in, line);) {
    std::istringstream s(line);
    std::string kind, l, r, l2, r2;
    int from;
    s >> kind >> from >> l >> r;
    if (kind == "s") {
      if (seen++ == start) { at = from; left.push(far_first(l)); right.push(far_first(r)); s >> w; }
      continue;
    }
    Move m;
    if (kind == "e") { m.event = true; s >> m.to; }
    else { s >> m.w >> m.h >> m.to >> l2 >> r2; m.l = far_first(l2); m.r = far_first(r2); }
    leaves[from].push_back({l == "." ? "" : l, r == "." ? "" : r, m});
  }
  // The words of a position are tried one after the other; cells looked at but not used go back.
  while (w < limit) {
    char a[16], b[16];
    size_t na = 0, nb = 0;
    const Leaf* hit = nullptr;
    for (const Leaf& f : leaves[at]) {
      while (na < f.l.size()) a[na++] = left.pop() + '0';
      while (nb < f.r.size()) b[nb++] = right.pop() + '0';
      if (!f.l.compare(0, f.l.size(), a, f.l.size()) && !f.r.compare(0, f.r.size(), b, f.r.size())) { hit = &f; break; }
    }
    if (!hit) { printf("no move at position %d\n", at); return 1; }
    if (hit->m.event) { printf("event %d after %ld steps of table W\n", hit->m.to, w); return 0; }
    while (na > hit->l.size()) left.cells.push_back(a[--na] - '0');
    while (nb > hit->r.size()) right.cells.push_back(b[--nb] - '0');
    left.push(hit->m.l);
    right.push(hit->m.r);
    w += hit->m.w, h += hit->m.h, at = hit->m.to, moves++;
  }
  printf("no event in %ld steps of table W and %ld more of table H (%ld moves, tape %zu)\n", w, h, moves,
         left.cells.size() + right.cells.size());
}
