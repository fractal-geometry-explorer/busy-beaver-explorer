// The long run around branchmap.h: checkpoints, close calls, the halt.
//
// H is a map M with: name of the count, load/print of a state as text, close(s) = distance to the halt at a step that
// one() refuses, and near(s), which does that step exactly and returns false on a halt.
//   prog run TARGET STATEFILE   from the state in STATEFILE to TARGET, saved every 5 minutes; close calls go to
//                               STATEFILE.near, a halt to STATEFILE.halt; PROGRESS is written in $LR_CKPT if it is set
//   prog exact TARGET < state   the same map one step at a time, printed when n >= TARGET (to check a run against)
#pragma once
#include "branchmap.h"
#include <algorithm>
#include <cstring>
#include <ctime>

namespace branchmap {
template <class H> class Hunt {
  std::string file;
  static bool write(const std::string &path, const char *mode, const std::string &text) {
    FILE *f = fopen(path.c_str(), mode); if (!f) return false;
    const bool ok = fputs(text.c_str(), f) >= 0; return !fclose(f) && ok; }
  void put(const std::string &path, const std::string &text) const {
    if (!write(path + ".tmp", "w", text) || rename((path + ".tmp").c_str(), path.c_str())) { perror(path.c_str()); exit(4); } }
  // near the cut: exact steps until one() accepts the state again
  bool pass(State &s) const {
    while (true) {
      const I d = H::close(s);
      if (!file.empty() && d >= -3 && d <= 3) write(file + ".near", "a", "d " + std::to_string(d) + " " + H::text(s));
      if (!H::near(s)) return false;
      State probe = s; if (H::one(probe)) return true; } }

 public:
  int main(int argc, char **argv) {
    if (argc < 3) return fprintf(stderr, "usage: run TARGET STATEFILE | exact TARGET < state\n"), 2;
    const I target = atoll(argv[2]); State s;
    if (!strcmp(argv[1], "exact")) {
      if (!H::load(stdin, s)) return 2;
      while (s.n < target) if (!H::one(s) && !pass(s)) return printf("HALT %s", H::text(s).c_str()), 0;
      return printf("%s", H::text(s).c_str()), 0; }
    if (argc < 4) return 2;
    file = argv[3];
    FILE *f = fopen(argv[3], "r"); if (!f || !H::load(f, s)) return fprintf(stderr, "no state in %s\n", argv[3]), 2;
    fclose(f);
    static const Engine<H> engine; const char *dir = getenv("LR_CKPT"); time_t saved = time(0);
    while (true) {
      const I next = std::min<I>(target, s.n + 20000000000);
      bool halt = false; while (s.n < next && !halt) if (!engine.run(s, next) && !pass(s)) halt = true;
      if (!halt && s.n < target && time(0) - saved < 300) continue;
      saved = time(0); put(file, H::text(s));
      if (halt) put(file + ".halt", "HALT after " + H::text(s));
      if (dir) put(std::string(dir) + "/PROGRESS", (halt ? "HALT " : "no halt yet: ") + H::text(s));
      if (halt || s.n >= target) return printf("%s %s", halt ? "HALT" : "done", H::text(s).c_str()), 0; } } };
}  // namespace branchmap
