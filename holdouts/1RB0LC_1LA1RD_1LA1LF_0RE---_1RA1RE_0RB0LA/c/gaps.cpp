// gaps.cpp : the long gaps of X(0, M, b) as the left end comes to them
//
//   g++ -O2 -o gaps gaps.cpp && ./gaps B LAST [FIRST]
//
// Looks at every third arrival at the left end from FIRST to LAST.  A gap is a run of 12 or more pieces t_5.  While the
// left end eats a gap that holds no wall any more, it gets one shorter in three arrivals, so arrival + 3 * length stays
// the same; that number is the arrival at which the gap will be gone.  Printed for every gap seen so at least 5 times:
// that number, the first arrival at which it was seen so, and its length then.
#define NO_MAIN
#include "returns.cpp"

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: gaps B LAST [FIRST]\n"); return 1; }
  ll last = atoll(argv[2]), first = argc > 3 ? atoll(argv[3]) : 1, arrivals = 0, end = 0, seen = 0, at = 0, length = 0;
  bool away = true;
  read_table();
  start(atoll(argv[1]));
  auto close = [&] { if (seen >= 5) { printf("%lld %lld %lld\n", end, at, length); fflush(stdout); } seen = 0; };
  while (arrivals < last) {
    if (!move()) { printf("HALT\n"); return 0; }
    if (!arrival(away) || ++arrivals < first || arrivals % 3) continue;
    vector<Run> tape = pieces();
    auto gap = [](const Run &x) { return x.len == 11 && x.cut == 0 && x.n >= 12; };
    size_t i = 0;
    while (i < 5 && i < tape.size() && !gap(tape[i])) i++;
    if (i == 5 || i == tape.size()) continue;
    size_t j = i + 1;
    while (j < tape.size() && !gap(tape[j])) j++;
    if (j == tape.size()) continue;           // no second gap: the tape is still being written
    if (arrivals + 3 * tape[i].n != end) { close(); end = arrivals + 3 * tape[i].n; at = arrivals; length = tape[i].n; }
    seen++;
  }
  close();
}
