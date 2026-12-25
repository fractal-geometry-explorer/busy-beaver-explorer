// crossing.cpp : what becomes of the words and wall groups on a tape once the walls have crossed the words.
// Used by py/wall_table.py.
//
// Input, one question a line:   STATE CELLS N RUN RUN ...     as for wordmap.cpp
// Runs of N or more t_5 cut the tape into the left end, atoms and the right end.  An atom with a wall (a cut between
// two 1s) moves to the right, the others drift to the left.  The machine runs until no wall atom has a word to its
// right, and nothing but the long runs has changed for 24 arrivals at the left end, and stops at the next arrival at
// which the left end is as at the start.  Output:
//   arrivals | left end | right end | runs from the first long run to the last
// or "halted", "right end" (the right end was disturbed before that), "no rest".
#define NO_MAIN
#include "returns.cpp"
#include <iostream>
#include <sstream>
#include <string>

string text(const vector<Run> &t, size_t from, size_t to) {
  ostringstream out;
  for (size_t i = from; i < to; i++) out << t[i].len << ':' << t[i].cut << ':' << t[i].n << ' ';
  return out.str();
}

vector<Run> load(istringstream &in, const string &left) {
  vector<int> cells;
  vector<Run> t;
  int c = left[0] - '0', len, cut;
  ll n;
  char colon;
  while (in >> len >> colon >> cut >> colon >> n) {
    t.push_back({len, cut, n});
    for (ll k = 0; k < n; k++) {
      for (int i = 0; i < len; i++) { cells.push_back(c); c ^= 1; }
      c ^= 1;
    }
  }
  l.clear(); r.clear();
  for (size_t i = 0; i < left.size(); i++) cell(l, cells[i]);
  for (size_t i = cells.size(); i-- > left.size();) cell(r, cells[i]);
  return t;
}

int main() {
  const double LIMIT = 3e9;
  read_table();
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    string left;
    ll many;
    in >> q >> left >> many;
    vector<Run> t = load(in, left);
    auto is_long = [&](const Run &x) { return x.len == 11 && x.cut == 0 && x.n >= many; };
    size_t i, j;
    auto ends = [&]() {
      i = 0; j = t.size();
      while (i < t.size() && !is_long(t[i])) i++;
      while (j > 0 && !is_long(t[j - 1])) j--;
    };
    ends();
    const string front = text(t, 0, i), back = text(t, j, t.size());
    steps = 0;
    facing_left = true;
    ll arrivals = 0, still = 0;
    bool away = true;
    string answer = "no rest", atoms;
    while (steps < LIMIT) {
      if (!move()) { answer = "halted"; break; }
      if (!arrival(away)) continue;
      arrivals++;
      t = pieces();
      ends();
      if (i == t.size()) break;
      if (text(t, j, t.size()) != back) { answer = "right end"; break; }
      string now;
      bool behind = false, wall = false, in_atom = false, crossed = true;
      for (size_t k = i; k < j; k++) {
        if (is_long(t[k])) {
          if (in_atom && behind && !wall) crossed = false;
          behind |= wall;
          in_atom = wall = false;
          now += "/ ";
        } else {
          in_atom = true;
          wall |= t[k].cut == 1;
          now += text(t, k, k + 1);
        }
      }
      still = crossed && now == atoms ? still + 1 : 0;
      atoms = now;
      if (still >= 24 && text(t, 0, i) == front) {
        answer = to_string(arrivals) + "|" + front + "|" + back + "|" + text(t, i, j);
        break;
      }
    }
    cout << answer << endl;
  }
}
