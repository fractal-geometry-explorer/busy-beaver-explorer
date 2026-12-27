// 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---: how far the odd gap gets, by a rule with seven states, and what a stage
// wears off the list of gaps.  Built on the exact stage program stage.cpp.
//
// usage: g++ -O2 -std=c++17 -o oddgap oddgap.cpp; ./oddgap walk STAGES     the rule against the run, and the wear of the list
//                                                 ./oddgap change STAGE    fewest runs 5^k to lengthen for a halt in this stage
#include <climits>
#include <map>
#define main stage_main
#include "stage.cpp"
#undef main

// The odd gap b = 3 q + r goes from the near end to the far end; each gap on its way counts only as 2 or 5 mod 6.
// R0, R1: r = 0, q even or odd.  F0, F1: r = 1 before a gap, q even or odd.  B0, B1: the same, one step of 3 later.
// N: the next gap becomes the odd gap, one larger.  STOP: the odd gap is gone.  At the far gap F0 and F1 halt.
enum { R0, R1, F0, F1, B0, B1, N, STOP };
static const int WALK[7][2] = {{F0, F1}, {R0, R1}, {N, B1}, {STOP, B0}, {B1, N}, {B0, STOP}, {R1, R0}};

static int walk(int state, ll gap, ll count) {
  if (count > 8) count = 4 + count % 4;  // both kinds of gap act with period 1, 2 or 4 after at most three gaps
  while (count-- && state != STOP) state = WALK[state][gap % 6 == 5];
  return state;
}

struct Run {
  ll gap, count;
};

static vector<Run> runs(const vector<ll>& gaps) {  // without the far gap
  vector<Run> r;
  for (size_t i = 1; i < gaps.size(); i++) {
    if (r.size() && r.back().gap == gaps[i]) r.back().count++;
    else r.push_back({gaps[i], 1});
  }
  return r;
}

static void walk_mode(ll stages) {
  Machine m;
  ll right = 0, wrong = 0;
  vector<ll> pieces;     // the untouched pieces `5^k 2 2` or `5^k 2 8`, far one last
  size_t first = 0;      // the nearest one still untouched
  ll total = 0;
  map<ll, ll> remainder;
  vector<ll> left;
  for (ll s = 0; s < stages; s++) {
    vector<ll> old = m.gaps;
    ll ones = m.ones, i = (ll)old.size() - 1;
    for (int state = ones / 3 % 2 ? R1 : R0; i > 0; i--)
      if ((state = WALK[state][old[i] % 6 == 5]) == STOP) break;
    if (!m.stage()) Machine::fail("a halt");
    if (s > 20 && ones && m.reach >= 0) (m.reach == i ? right : wrong)++;
    size_t k = 1, j = 1;
    while (k < m.gaps.size() && m.gaps[k] == 5) k++;
    while (j < old.size() && k + 1 + j < m.gaps.size() && old[j] == m.gaps[k + 1 + j]) j++;  // old gaps 1 .. j - 1 are kept
    while (first < pieces.size() && total > (ll)j - 1) total -= pieces[first++];
    pieces.push_back(k + 1);
    total += k + 1;
    left.push_back(pieces.size() - first);
    if (s > 50) remainder[(k - 1) % 4]++;
  }
  printf("the rule gives the way of the odd gap in %lld stages, not in %lld\n", right, wrong);
  printf("new runs 5^k, k mod 4:");
  for (auto& [r, c] : remainder) printf(" %lld: %lld", r, c);
  printf("\nuntouched pieces of the list, fewest from stage s on:");
  for (ll s = 50; s < stages; s *= 2) {
    ll fewest = LLONG_MAX;
    for (ll t = s; t < stages; t++) fewest = min(fewest, left[t]);
    printf(" %lld: %lld", s, fewest);
  }
  puts("");
}

static void change_mode(ll stage) {
  Machine m;
  for (ll s = 0; s < stage; s++)
    if (!m.stage()) Machine::fail("a halt");
  vector<Run> r = runs(m.gaps);
  const int never = INT_MAX / 2;
  // best[i][s]: fewest changes in the i farthest runs so that the odd gap, in state s before them, halts at the far gap
  vector<vector<int>> best(r.size() + 1, vector<int>(8, never)), how(r.size() + 1, vector<int>(8, 0));
  best[0][F0] = best[0][F1] = 0;
  for (size_t i = 0; i < r.size(); i++)
    for (int s = R0; s < STOP; s++)
      for (int e = 0; e < 4; e++) {  // k grows by 5 e: k mod 5 stays as in the run, k mod 4 takes every value
        if (e && (r[i].gap != 5 || r[i].count < 5)) break;
        int cost = best[i][walk(s, r[i].gap, r[i].count + 5 * e)] + (e > 0);
        if (cost < best[i + 1][s]) best[i + 1][s] = cost, how[i + 1][s] = e;
      }
  int s = m.ones / 3 % 2 ? R1 : R0, need = best[r.size()][s];
  if (!m.ones || need >= never) {
    puts("no choice of longer runs makes the odd gap halt in this stage");
    return;
  }
  m.print(stage);
  for (size_t i = r.size(); i > 0; i--) {
    int e = how[i][s];
    r[i - 1].count += 5 * e;
    m.width += 10 * e;  // the width is the sum of (g + 1) / 3 over the gaps g, up to one
    s = walk(s, r[i - 1].gap, r[i - 1].count);
  }
  m.gaps.resize(1);
  for (auto& x : r) m.gaps.insert(m.gaps.end(), x.count, x.gap);
  printf("%d runs made longer:\n", need);
  m.print(stage);
  puts(m.stage() ? "no halt" : "HALT");
}

int main(int argc, char** argv) {
  if (argc == 3 && !strcmp(argv[1], "walk")) walk_mode(atoll(argv[2]));
  else if (argc == 3 && !strcmp(argv[1], "change")) change_mode(atoll(argv[2]));
  else return fprintf(stderr, "usage: oddgap walk STAGES | oddgap change STAGE\n"), 2;
}
