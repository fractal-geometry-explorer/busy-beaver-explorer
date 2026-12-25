// meetings.cpp : the bad meetings (py/one_wall.py) in a run: a wall that comes upon three pieces t_2 in a row, the first
// of them at the first place of a pair.  Used by py/bad_meetings.py.
//
//   ./meetings run B FIRST LAST        the run of X(0, M, b), arrivals FIRST to LAST at the left end
//   ./meetings tape LAST               a tape from the input, as for follow.cpp but without the line of arrivals
//
// A wall <4>' <2> y takes one place together with the piece y, and the pairs start there.  At every arrival each wall in
// this form is followed for REACH places, a little more than it runs until its next picture.  For a bad meeting not yet
// seen at the arrival before, one line: arrival, places from there to the next wall or the right end, w or e for which
// of the two it is, charges from the three pieces on (at most SHOW).  At the end: "walls" and their number of pictures.
#define NO_MAIN
#include "returns.cpp"
#include <iostream>
#include <set>
#include <sstream>

const int REACH = 8, SHOW = 40;

int main(int argc, char **argv) {
  read_table();
  bool real = string(argv[1]) == "run";
  ll first = 0, last = atoll(argv[argc - 1]);
  if (real) { start(atoll(argv[2])); first = atoll(argv[3]); }
  else {
    string left;
    cin >> q >> left;
    load(cin, left);
  }
  set<string> before;
  ll arrivals = 0, pictures = 0;
  bool away = true;
  while (arrivals < last) {
    if (!move()) { printf("halted at %lld\n", arrivals); return 0; }
    if (!arrival(away) || ++arrivals < first) continue;
    vector<Run> t = pieces();
    set<string> now;
    for (size_t i = 1; i + 2 < t.size(); i++) {
      if (t[i].len != 4 || t[i].cut != 1 || t[i + 1].len != 2 || t[i + 1].cut || t[i + 1].n != 1) continue;
      vector<int> line;                     // the charges in front of the wall
      ll places = 0;
      size_t j = i + 2;
      for (; j < t.size() && t[j].cut == 0 && t[j].len % 6 == 5; j++) {
        for (ll k = 0; k < t[j].n && line.size() < REACH + SHOW; k++) line.push_back((t[j].len - 11) / 6);
        places += t[j].n;
      }
      if (line.empty()) continue;
      line[0]++;                            // the wall has 6 cells itself
      pictures++;
      vector<int> after = line;
      for (size_t k = 0; k < REACH && k + 2 < line.size(); k += 2) {
        if (after[k] >= 0) { after[k + 1]++; continue; }
        if (after[k + 1] != -1 || after[k + 2] != -1) continue;
        string text = to_string(places - (ll)k) + (j < t.size() && t[j].cut == 2 ? " e" : " w");
        for (size_t p = k; p < line.size() && p < k + SHOW; p++) text += " " + to_string(line[p]);
        now.insert(text);
        break;
      }
    }
    for (const string &x : now) if (!before.count(x)) printf("%lld %s\n", arrivals, x.c_str());
    before = now;
  }
  printf("walls %lld\n", pictures);
}
