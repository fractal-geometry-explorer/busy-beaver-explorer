// rightmemo: exact simulator for a 2-symbol Turing machine from blank tape that remembers what whole right parts of the tape do.
// The tape right of the head is a list of cells in shared memory (equal lists are one node).  Every step to the right is a call:
// (list right of the border, state) -> (list when the head comes back over the border, state, steps), and calls are remembered.
// A trip over a long stretch that comes back unchanged, or only moved by a few cells, then costs one lookup.
// Works for one side of the tape; `mirror` runs the machine with left and right exchanged.  Lean counterpart: tools/lean/TM/RightMemo.lean.
// usage: rightmemo MACHINE SECONDS [mirror]      (about 700 MB)
// prints: MACHINE side, steps made, cells left and right of the head, moves of this program; or HALT and the step of the halting configuration
//   g++ -O2 -o rightmemo rightmemo.cpp
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128;

const u32 NODES = 1u << 24, HASH = 1u << 25, CALLS = 1u << 22, NONE = ~0u;
struct Rule { char w, right; signed char s; } rule[6][2];   // s = -1: halt
struct Call { u32 r = NONE, r2; u128 t; char p, q; };        // entered in state p on r: back in state q on r2 after t steps
struct Cell { char c, p; u32 r; u128 t0; };                  // a cell left of the head, and the call that entered it at step t0
vector<u32> tl(NODES + 4), ht(HASH); vector<char> hd(NODES + 4); vector<Call> calls(CALLS); u32 cnt = 1;   // node 0: blank tape

static u64 mix(u64 x) { x *= 0x9E3779B97F4A7C15ull; return x ^ (x >> 29); }
static u32 cons(int c, u32 r) {
  if (!c && !r) return 0;
  u32 h = mix(((u64)r << 1) | c) & (HASH - 1);
  while (ht[h]) { u32 i = ht[h]; if (tl[i] == r && hd[i] == c) return i; h = (h + 1) & (HASH - 1); }
  tl[cnt] = r; hd[cnt] = c; ht[h] = cnt; return cnt++;
}
static string dec(u128 x) { string s; do s += char('0' + (int)(x % 10)), x /= 10; while (x); reverse(s.begin(), s.end()); return s; }

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: rightmemo MACHINE SECONDS [mirror]\n"); return 2; }
  bool mirror = argc > 3; double limit = atof(argv[2]);
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char* q = argv[1] + 7 * s + 3 * b;
    rule[s][b] = q[0] == '-' ? Rule{0, 0, -1} : Rule{char(q[0] - '0'), char((q[1] == 'R') != mirror), (signed char)(q[2] - 'A')};
  }
  vector<Cell> left{{0, 0, NONE, 0}}; u32 R = 0; int s = 0; u128 T = 0; u64 moves = 0; auto start = chrono::steady_clock::now();
  while (true) {
    if (!(++moves & 0xfffff) && chrono::duration<double>(chrono::steady_clock::now() - start).count() > limit) break;
    if (cnt > NODES - 4) {                                   // full: keep only the present tape, forget all calls
      vector<char> w; for (u32 i = R; i; i = tl[i]) w.push_back(hd[i]);
      if (w.size() > NODES / 2) { puts("tape too long"); break; }
      fill(ht.begin(), ht.end(), 0); cnt = 1; for (auto& m : calls) m.r = NONE; for (auto& x : left) x.r = NONE;
      R = 0; for (size_t i = w.size(); i--;) R = cons(w[i], R);
    }
    Cell& x = left.back(); Rule n = rule[s][(int)x.c];       // the last cell of `left` is under the head
    if (n.s < 0) { printf("%s%s HALT %s\n", argv[1], mirror ? " mirror" : "", dec(T).c_str()); return 0; }
    x.c = n.w; s = n.s; T++;
    if (n.right) {
      Call& m = calls[mix((u64)R * 8 + s) & (CALLS - 1)];
      if (m.r == R && m.p == s) { R = m.r2; T += m.t; s = m.q; }
      else { left.push_back({hd[R], (char)s, R, T}); R = tl[R]; }
    } else {
      Cell y = x; left.pop_back(); R = cons(y.c, R);
      if (y.r != NONE) calls[mix((u64)y.r * 8 + y.p) & (CALLS - 1)] = Call{y.r, R, T - y.t0, y.p, (char)s};
      if (left.empty()) left.push_back({0, 0, NONE, 0});
    }
  }
  size_t w = 0; for (u32 i = R; i; i = tl[i]) w++;
  printf("%s%s steps %s left %zu right %zu moves %llu\n", argv[1], mirror ? " mirror" : "", dec(T).c_str(), left.size(), w, (unsigned long long)moves);
}
