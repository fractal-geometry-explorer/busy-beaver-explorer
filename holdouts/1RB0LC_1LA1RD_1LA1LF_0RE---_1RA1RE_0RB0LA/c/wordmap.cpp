// wordmap.cpp : what one word on an otherwise empty tape turns into.  Used by py/round_rule.py.
//
// Input, one question a line:   STATE CELLS N RUN RUN ...
//   the tape as runs "length:cut:pieces" (see returns.cpp) from the left end on, with the head in STATE turning left
//   over the first cells CELLS; N is the count from which a run of t_5 is "long".
// The machine runs until the first word behind the left end has been eaten and both ends are at rest: for 24 arrivals
// at the left end there is no wall (two 1s in a row) between the first and the last long run and the pieces outside
// them repeat with a period of at most 8.  Output, taken at the arrival of the period with the smallest left word:
//   STATE CELLS | left word | right word | first run, last run (-1: the same), arrivals | runs between them
#define NO_MAIN
#include "returns.cpp"
#include <deque>
#include <iostream>
#include <sstream>
#include <string>

const size_t REST = 24, PERIOD = 8;
struct Rest { string start, left, right, middle; ll first, last, arrivals; };

string text(const vector<Run> &t, size_t from, size_t to) {
  ostringstream out;
  for (size_t i = from; i < to; i++) out << t[i].len << ':' << t[i].cut << ':' << t[i].n << ' ';
  return out.str();
}

void load(istringstream &in, const string &left) {
  vector<int> cells;
  int c = left[0] - '0', len, cut;
  ll n;
  char colon;
  while (in >> len >> colon >> cut >> colon >> n)
    for (ll k = 0; k < n; k++) {
      for (int i = 0; i < len; i++) { cells.push_back(c); c ^= 1; }
      c ^= 1;
    }
  l.clear(); r.clear();
  for (size_t i = 0; i < left.size(); i++) cell(l, cells[i]);
  for (size_t i = cells.size(); i-- > left.size();) cell(r, cells[i]);
}

size_t period(const deque<Rest> &h, string Rest::*word) {
  for (size_t p = 1; p <= PERIOD; p++) {
    bool same = true;
    for (size_t i = p; i < h.size() && same; i++) same = h[i].*word == h[i - p].*word;
    if (same) return p;
  }
  return 0;
}

int main() {
  const double LIMIT = 3e10;
  read_table();
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    string left;
    ll many;
    in >> q >> left >> many;
    load(in, left);
    steps = 0;
    facing_left = true;
    deque<Rest> h;
    ll arrivals = 0, before = -1;
    bool away = true, eaten = false, halted = false, found = false;
    while (steps < LIMIT && !found) {
      if (!move()) { halted = true; break; }
      if (!arrival(away)) continue;
      arrivals++;
      vector<Run> t = pieces();
      auto is_long = [&](const Run &x) { return x.len == 11 && x.cut == 0 && x.n >= many; };
      size_t i = 0, j = t.size();
      while (i < t.size() && !is_long(t[i])) i++;
      while (j > 0 && !is_long(t[j - 1])) j--;
      if (i == t.size()) { h.clear(); continue; }
      if (before >= 0 && t[i].n > before + many / 2) eaten = true;
      before = t[i].n;
      bool one = j == i + 1, wall = false;
      size_t end = one ? j : j - 1;
      for (size_t k = i + 1; k < end; k++) wall |= t[k].cut == 1;
      if (!eaten || wall) { h.clear(); continue; }
      string start = to_string(q) + " ";
      for (Item &x : l) start += char('0' + x.form);
      h.push_back({start, text(t, 0, i), text(t, j, t.size()), text(t, i + 1, end), t[i].n, one ? -1 : t[j - 1].n, arrivals});
      if (h.size() > REST) h.pop_front();
      if (h.size() < REST || h.front().middle != h.back().middle) continue;
      size_t p = period(h, &Rest::left);
      if (!p || !period(h, &Rest::right)) continue;
      size_t best = 0;
      for (size_t k = 1; k < p; k++) if (h[k].left < h[best].left) best = k;
      Rest &x = h[best];
      cout << x.start << '|' << x.left << '|' << x.right << '|' << x.first << ' ' << x.last << ' ' << x.arrivals << '|'
           << x.middle << endl;
      found = true;
    }
    if (!found) cout << (halted ? "halted" : "no rest") << endl;
  }
}
