// The left list of 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA, run alone (rules and proof: lean/ListRec.lean).
// From step 16,063 the tape is  left list, 2n blocks of 3, the core, 3, head  and one round (four turns at the right
// end) applies the word s s s h s h to the left list and adds two 3s.  The left list starts as 3 5 6 6 4 3 3 6 6 6.
// Every rule has a fixed step count, so the machine steps are counted exactly.
//
//   g++ -O2 -o leftlist leftlist.cpp && ./leftlist 65536          rounds, with the moves that reach the leftmost block
//   ./leftlist 1000 check                                         compare each round with the machine itself
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
typedef std::vector<int> L;  // left to right, the nearest block last
struct Halt {};
struct RunsLeft {};
static long long steps;
static bool inleft;                       // a move of the left list, not of the core
static std::map<int, long> tip[2];        // block length at the leftmost block, by move
static std::vector<long> hpos; static long tipmoves;
static void s(L &), h(L &);
static void walk(L &a, int r, int z) {    // D walks back over 111 0^z 1^r 0
  for (; z >= 2; z -= 2) { steps += 10; h(a); }
  if (z == 0) { steps += 3 * r + 10; a.push_back(3 + r); } else { steps += 3 * r + 11; a.push_back(3); a.push_back(r); }
}
static void erase(L &a, int r, int b) {   // A on a block of b, r 1s on its right
  steps += b + 1;
  if (a.empty()) {
    if (b == 1) { steps += 3 * r + 2; a = {1 + r}; }
    else if (b == 2) { steps += 3 * r + 3; a = {1, r}; }
    else if (b == 3) { steps += 3 * r + 18; a = {4 + r}; }
    else if (b == 4) { steps += 3 * r + 19; a = {4, r}; }
    else { steps += 18; a = {3}; s(a); walk(a, r, b - 5); }
  } else if (b == 1) { steps += 3 * r + 2; a.back() += 1 + r; }
  else if (b == 2) { steps += 3 * r + 3; a.back()++; a.push_back(r); }
  else { steps += 2; s(a); walk(a, r, b - 3); }
}
static void note(int m, const L &a) {
  if (inleft && a.size() == 1) { tip[m][a[0]]++; tipmoves++; if (m) hpos.push_back(tipmoves); }
}
static void s(L &a) {                      // a turn with the nearest block one longer
  note(0, a);
  int b = a.back(); a.pop_back();
  if (b == 1) throw Halt();
  if (b == 2) { h(a); return; }
  steps += 6; erase(a, 2, b - 2);
}
static void h(L &a) {                      // a turn with a block 3 in front
  if (a.empty()) throw RunsLeft();
  note(1, a);
  int b = a.back(); a.pop_back();
  steps += 9; erase(a, 3, b);
}
static const int CORE[16] = {6, 5, 7, 4, 6, 3, 2, 3, 3, 2, 3, 2, 4, 3, 9, 6};
static const char *TT = "1RB0LA0RC1LF0RD0LA1LD0LE1RB1LF---1LA";
int main(int c, char **v) {
  long N = c > 1 ? atol(v[1]) : 1000; bool check = c > 2;
  L a = {3, 5, 6, 6, 4, 3, 3, 6, 6, 6};
  std::vector<char> t; long hd = 0, off = 1 << 20; int st = 0; long long done = 0;
  if (check) { t.assign(1 << 22, 0); hd = off; }
  // The four turns cost base[0] + base[1] n steps outside the left list: measured on a stand-in left list 3 5 5 5 5 5 5
  // with n = 0 and 1, whose own cost is subtracted.
  long long base[2];
  for (int k = 0; k < 2; k++) {
    L x = {3, 5, 5, 5, 5, 5, 5}, y = x;
    steps = 0; s(x); s(x); s(x); h(x); s(x); h(x); base[k] = -steps;
    y.insert(y.end(), 2 * k, 3); y.insert(y.end(), CORE, CORE + 16);
    steps = 0; for (int i = 0; i < 4; i++) { h(y); steps += 10; }
    base[k] += steps;
  }
  base[1] -= base[0]; steps = 16063;
  long next = 1; size_t seen = 0;
  try {
    for (long n = 0; n <= N; n++) {
      if (check) {                         // the machine at the step counted so far, against the predicted tape
        for (; done < steps; done++) {
          const char *q = TT + 6 * st + 3 * t[hd];
          if (q[0] == '-') { puts("the machine halted"); return 1; }
          t[hd] = q[0] - '0'; hd += q[1] == 'R' ? 1 : -1; st = q[2] - 'A';
        }
        L all = a; all.insert(all.end(), 2 * n, 3); all.insert(all.end(), CORE, CORE + 16); all.push_back(3);
        long p = hd - 1; bool ok = st == 3 && !t[hd] && !t[p]; p--;
        for (size_t i = all.size(); ok && i-- > 0;) { ok = !t[p--]; for (int k = 0; ok && k < all[i]; k++) ok = t[p--]; }
        while (ok && p >= 0) ok = !t[p--];
        if (!ok) { printf("round %ld: the machine at step %lld differs\n", n, steps); return 1; }
      }
      if (n == next || n == N) {
        long w = 0; for (int b : a) w += b + 1;
        long lo = 1L << 40, sum = 0, cnt = 0;
        for (size_t i = std::max<size_t>(seen, 1); i < hpos.size(); i++) { long g = hpos[i] - hpos[i - 1] - 1; lo = std::min(lo, g); sum += g; cnt++; }
        printf("round %ld step %lld: %zu blocks, %ld cells, longest %d; at the leftmost block:", n, steps, a.size(), w, *std::max_element(a.begin(), a.end()));
        for (int m = 0; m < 2; m++) for (auto &x : tip[m]) printf(" %c on %d %ld,", "sh"[m], x.first, x.second);
        if (cnt) printf(" s between two h since the last line: mean %.1f, least %ld", (double)sum / cnt, lo);
        puts(""); fflush(stdout); seen = hpos.size(); next *= 2;
      }
      if (n == N) break;
      inleft = true; s(a); s(a); s(a); h(a); s(a); h(a); inleft = false;
      steps += base[0] + base[1] * n;
    }
  } catch (Halt) { printf("halt, after step %lld\n", steps); return 0; }
  catch (RunsLeft) { printf("runs left for ever, after step %lld\n", steps); return 0; }
  if (check) printf("rounds 0 to %ld agree with the machine, %lld steps\n", N, steps);
}
