// follow.cpp : the tapes at given arrivals at the left end, from a given tape.  Used by py/word_recursion.py.
//
// Input: a line with the arrivals in increasing order, then a line   STATE CELLS RUN RUN ...   as for wordmap.cpp.
// Output: the runs of each tape, one line a tape.
#define NO_MAIN
#include "returns.cpp"
#include <iostream>
#include <sstream>

int main() {
  read_table();
  string first, second, left;
  getline(cin, first);
  getline(cin, second);
  istringstream stops(first), in(second);
  in >> q >> left;
  load(in, left);
  ll arrivals = 0, stop;
  bool away = true;
  while (stops >> stop) {
    while (arrivals < stop) {
      if (!move()) { cout << "halted" << endl; return 0; }
      if (arrival(away)) arrivals++;
    }
    vector<Run> t = pieces();
    cout << text(t, 0, t.size()) << endl;
  }
}
