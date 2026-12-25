// Separated walls, all trips at once: follow the trips that get past one fixed place instead of the word.
//
//   g++ -O2 -std=c++17 -o places places.cpp && ./places FORM DEPTH
//   FORM  separated : entries 1, 3, 4; each stretch between two consecutive 4s is not empty, not `1`, not `111`
//         pairs     : entries 1 and 3 only
//         touching  : any entries 1, 3, 4 (a check that the method finds halts)
//
// A trip that stops left of a place does nothing to its right. So what happens to the right of a place depends only on the list of
// states in which trips pass it. At the left end every trip arrives in state W, p = 2 (a plain pass). After any prefix the list is
// finitely many states followed by plain passes for ever: one more entry is a cell that starts with that entry, takes the old
// list, rewrites its own contents at every trip and hands on a new list. The run for one entry ends when the old list is used up and a plain
// pass leaves the cell unchanged and goes on as a plain pass; from then on nothing changes. Prefixes with the same list are the same
// from there on, so a breadth-first search over (position in the form, list) covers every word. When all pairs of depth < DEPTH are done
// without a halt, no word of the form with at most DEPTH entries ever halts, whatever the number of trips.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
typedef std::string Str;
struct State { char kind; int p, x; };  // W, S, Z, z: reading; K: stopped, the rest is copied

static void block(Str& out, int x, int& p) {
  if (x == 1) { p += 3; return; }
  if (x % 2 == 0) { out += char(1 + p); out.append(x / 2 - 1, 1); }
  else { out += char(2 + p); out.append((x - 3) / 2, 1); }
  p = 2;
}

static bool step(State& s, int a, Str& out) {  // false: halt
  switch (s.kind) {
    case 'W': s.kind = 'S'; s.x = a + 1; return true;
    case 'S':
      if (a == 0) { s.kind = 'Z'; return true; }
      block(out, s.x, s.p);
      if (a == 1) { s.kind = 'W'; s.x = 0; return true; }
      out += char(1 + s.p); out += char(a - 2); s = {'K', 0, 0}; return true;
    case 'Z':
      if (a) { block(out, s.x + 3, s.p); out += char(a); s = {'K', 0, 0}; } else s.kind = 'z';
      return true;
    case 'z':
      if (a) return false;
      block(out, s.x + 1, s.p); out += char(1 + s.p); s = {'K', 0, 0}; return true;
  }
  out += char(a); return true;
}

int main(int argc, char** argv) {
  const Str form = argc > 1 ? argv[1] : "separated";
  const int depth = argc > 2 ? atoi(argv[2]) : 240;
  const int letters[3] = {1, 3, 4};
  std::vector<std::vector<int>> next;  // next position in the form for 1, 3, 4
  if (form == "pairs") next = {{0, 0, -1}};
  else if (form == "touching") next = {{0, 0, 0}};
  else if (form == "separated") next = {{0, 0, 1}, {2, 5, -1}, {3, 5, -1}, {4, 5, 1}, {5, 5, -1}, {5, 5, 1}};
  else { fprintf(stderr, "unknown form\n"); return 2; }

  std::unordered_map<Str, int> seen;  // key: position, then three bytes per state; trailing plain passes cut off
  std::vector<const Str*> todo; std::vector<int> from, at; std::vector<char> by;
  auto add = [&](const Str& key, int f, int letter) {
    auto r = seen.emplace(key, (int)todo.size());
    if (r.second) { todo.push_back(&r.first->first); from.push_back(f); by.push_back(letter); at.push_back(f < 0 ? 0 : at[f] + 1); }
  };
  add(Str(1, '\0'), -1, 0);
  size_t longest = 0, trips = 0, i = 0; int shown = 0;
  for (; i < todo.size() && at[i] < depth; i++) {
    if (at[i] >= shown + 60) { shown = at[i]; printf("  words up to %d entries: %zu lists\n", shown, i); fflush(stdout); }
    const Str key = *todo[i]; const size_t n = (key.size() - 1) / 3;
    if (n > longest) longest = n;
    for (int l = 0; l < 3; l++) {
      const int to = next[(int)key[0]][l];
      if (to < 0) continue;
      Str cell(1, char(letters[l])), out, made(1, char(to)); size_t keep = 1;
      for (size_t j = 0;; j++) {
        State s = {'W', 2, 0};
        if (j < n) s = {key[1 + 3 * j], key[2 + 3 * j], key[3 + 3 * j]};
        out.clear();
        for (char a : cell) if (!step(s, a, out)) {
          Str w(1, char('0' + letters[l]));
          for (int k = i; from[k] >= 0; k = from[k]) w.insert(w.begin(), char('0' + by[k]));
          printf("%s: HALT with %zu entries: %s\n", form.c_str(), w.size(), w.c_str()); return 1;
        }
        if (s.p > 100 || s.x > 100 || j > 1000000) { printf("no decision\n"); return 3; }
        const bool plain = s.kind == 'W' && s.p == 2;
        if (s.kind != 'K') { made += s.kind; made += char(s.p); made += char(s.x); if (!plain) keep = made.size(); }
        if (j + 1 > trips) trips = j + 1;
        if (j >= n && plain && out == cell) break;
        cell.swap(out);
      }
      made.resize(keep); add(made, i, letters[l]);
    }
  }
  printf("%s: no word with at most %d entries ever halts (%zu lists, longest %zu, at most %zu trips to settle an entry)%s\n",
         form.c_str(), depth, i, longest, trips, i == todo.size() ? " and the search is complete" : "");
}
