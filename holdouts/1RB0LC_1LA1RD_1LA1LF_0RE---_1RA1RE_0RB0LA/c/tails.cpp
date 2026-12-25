// tails.cpp : the last cells of the tape at each arrival at the left end, in the run of X(0, M, b).  Used by py/right_end.py.
//
//   ./tails B LAST        one line for each of the arrivals 1 to LAST: the last 200 cells up to the last 1
#define NO_MAIN
#include "returns.cpp"

int main(int argc, char **argv) {
  read_table();
  start(atoll(argv[1]));
  bool away = true;
  for (ll arrivals = 0, last = atoll(argv[2]); arrivals < last;) {
    if (!move()) return printf("halted\n"), 1;
    if (!arrival(away)) continue;
    arrivals++;
    string back;                      // from the right end on
    for (size_t i = 0; i < r.size() && back.size() < 300; i++) {
      if (r[i].form < 2) { back += char('0' + r[i].form); continue; }
      vector<int> w;
      for (int c : word(r[i].form, r[i].j)) w.push_back(c);
      for (ll k = 0; k < r[i].n && back.size() < 300; k++)
        for (size_t c = w.size(); c-- > 0;) back += char('0' + w[c]);
    }
    back = back.substr(back.find('1'), 200);
    reverse(back.begin(), back.end());
    puts(back.c_str());
  }
}
