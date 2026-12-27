// Which rule of lean/MCell.lean or lean/MSweep.lean applies at every event of the run of the mirrored table
// 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- (started in B; 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- mirrored).
//
// An event (`Ev`): A on a 0, a 0 on its left, and to its right Z* 11 Q* 01, then any tape
// (Z digits 0010, 1010; Q digits 0001, 0101).  This is every `Ev` of the run, not only those the stage follower lists.
// The classes 1 to 7 are the constructors of `Rule`.  Where none applies the event is printed with its step, and the
// left tape is tested for the words of lean/MSweep.lean: "8 clean" is where it has none (`GoodEnd`), "open" the rest
// (`OpenEnds`).  At the end: how many left tapes were tested for the words (all at the rare events, 1 in 64 of the
// others) and how many have one.
// The hypotheses of the rules (`LeftOK`, `UD`) are tested by running the visits on the tape and undoing them.
//
//   g++ -O2 -o /tmp/mcell mcell.cpp && /tmp/mcell 100000000        (about 1 s; 5000000000: about 1 to 2 minutes)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;

const int S = 1 << 16;
const ll CAP = 1000000000LL;  // a visit longer than this is reported as '?'
unsigned char t[S];
//            A              B              C              D              E              F
int W[6][2] = {{1, 0},        {1, 0},        {0, 0},        {1, 1},        {0, 0},        {0, 0}};
int M[6][2] = {{1, -1},       {-1, 1},       {1, -1},       {-1, 1},       {-1, 1},       {-1, 0}};
int Q[6][2] = {{1, 4},        {2, 4},        {0, 3},        {0, 1},        {2, 5},        {2, -1}};

bool is4(int j, const char *w) {
  for (int i = 0; i < 4; i++) if (t[j + i] != w[i] - '0') return false;
  return true;
}
int zend(int j) { while (is4(j, "0010") || is4(j, "1010")) j += 4; return j; }
// Z* 11 Q* 01 from cell j on
bool layout(int j) {
  j = zend(j);
  if (!(t[j] && t[j + 1])) return false;
  for (j += 2; is4(j, "0001"); j += 4) {}  // 0101 starts with the 01 that ends the layout
  return !t[j] && t[j + 1];
}

vector<pair<int, unsigned char>> undoLog;  // cells changed by the visits since the last undo, with their old values
bool saved[S];
bool cut;  // the last left visit was stopped after CAP steps
// run from cell j in state q until the head leaves j's side (side 1: j and rightwards, -1: j and leftwards)
char visit(int q, int j, int side) {
  int p = j;
  for (ll n = 0; n < CAP; n++) {
    int r = t[p];
    if (Q[q][r] < 0) return 'H';
    if (!saved[p]) { saved[p] = true; undoLog.push_back({p, t[p]}); }
    t[p] = W[q][r];
    p += M[q][r]; q = Q[q][r];
    if (side > 0 ? p < j : p > j) return "ABCDEF"[q];
  }
  return '?';
}
void undo() {
  for (auto &x : undoLog) { t[x.first] = x.second; saved[x.first] = false; }
  undoLog.clear();
}
// `linc` of `MStage.lean` on the left tape from cell j leftwards (lo: the leftmost cell visited): is it defined?
bool linc(int j, int lo) {
  ll need = 1;  // increments that enter the unit
  for (; j >= lo; ) {
    int a = t[j], b = t[j - 1], c = t[j - 2], d = t[j - 3], v;
    while (lo < j && !t[lo]) lo++;
    if (a && j == lo) return true;                                      // the top
    if (a && !b && c && !d) { need = min(2 * need, 1LL << 40); j -= 4; continue; }  // a separator doubles them
    if (c) return false;
    if (!a && b) v = 0; else if (a && b) v = 1; else if (a) v = 2; else return false;
    need = (v + need) / 3;
    if (!need) return true;
    j -= 3;
  }
  return false;
}
// `LeftOK` of the tape left of cell j (which is 0): by `linc` (`leftOK_of_linc`), or else the visit in D with the head
// on j is run and must end in E or F
bool leftOK(int j, int lo) {
  cut = false;
  if (linc(j - 1, lo)) return true;
  char e = visit(3, j, -1);
  cut = e == '?';
  undo();
  return e == 'E' || e == 'F';
}

// `words` and `startWords` of lean/MSweep.lean, read away from the event cell
const char *WORDS[] = {"110110010111", "00100010111", "00100100111", "10100010111", "0001000100", "1011001000", "1100100111", "001110101", "101110101", "1100111", "000001", "111000", "111011", "1111"};
const char *START[] = {"0010011100", "0011100"};
bool matchesLeft(int j, const char *w) {
  for (; *w; w++, j--) if (t[j] != *w - '0') return false;
  return true;
}
// `Clean` of the left tape from cell j leftwards
bool clean(int j, int lo) {
  for (; j >= lo - 12; j--) for (auto w : WORDS) if (matchesLeft(j, w)) return false;
  return true;
}

int main(int argc, char **argv) {
  ll N = argc > 1 ? atoll(argv[1]) : 100000000LL;
  // `stageEnd` (29 cells, in tape order) of `cell_q2`
  const char *END = "00101011010101010101010101010";
  int p = S / 2, q = 1, lo = p, hi = p, nend = strlen(END);
  map<string, pair<ll, ll>> count;
  ll tested = 0, dirty = 0;
  for (ll n = 0; n < N; n++) {
    if (q == 0 && !t[p] && !t[p - 1] && layout(p + 1)) {
      int j = p + 1, z = zend(j);
      string k;
      if (z > j && t[j]) k = "1 z1";
      else if (z == j && !t[j + 2] && layout(j + 3)) k = "2 q110";
      else if (z > j) k = leftOK(p - 1, lo) ? "3 z0" : "open z0";
      else {
        // Q = 1^w, 0 1^k or 1 0 1^k and then 01 00: `shape` 1, 2, 3, `e` the first cell after 01 00
        auto ones = [&](int i) { while (is4(i, "0101")) i += 4; return is4(i, "0100") ? i + 4 : 0; };
        int e, shape = 0;
        if ((e = ones(j + 2))) shape = 1;
        else if (is4(j + 2, "0001") && (e = ones(j + 6))) shape = 2;
        else if (is4(j + 2, "0101") && is4(j + 6, "0001") && (e = ones(j + 10))) shape = 3;
        if (shape == 1) k = t[p - 2] && !t[p - 3] && leftOK(p - 3, lo) ? "5 q1" : "open q1";
        else if (shape == 2) {
          bool same = true;
          for (int i = 0; i < nend; i++) if (t[p - nend + i] != END[i] - '0') same = false;
          k = same ? "6 q2" : "open q2";
        } else if (shape == 3) {
          int old = t[e - 1]; t[e - 1] = 1; bool g = layout(e - 1); t[e - 1] = old;  // is 1 T in the layout?
          k = g ? "7 q3" : "open q3";
        } else {
          string s;
          const char *in = "BFAB";
          for (int i = 0; i < 4; i++) { s += visit(in[i] - 'A', j, 1); if (s[i] != "ECEC"[i]) break; }
          bool unit = s == "ECEC" && layout(j);
          undo();
          k = unit && leftOK(p - 1, lo) ? "4 unit" : "open " + s;
        }
      }
      bool rare = k[0] == 'o' || k[0] >= '4';
      if (rare || (n & 63) == 0) { tested++; dirty += !clean(p - 1, lo); }
      if (k[0] == 'o') {
        bool good = clean(p - 1, lo) && (k == "open q1" || k == "open q2" || k == "open z0");
        if (k == "open q2") for (auto w : START) if (matchesLeft(p - 1, w)) good = false;
        if (good) k = "8 clean" + k.substr(4);
        printf("step %lld %s%s: ", n, k.c_str(), cut ? " (the left visit goes on for more than 10^9 steps)" : "");
        cut = false;
        int a = lo, b = hi;
        while (a < p && !t[a]) a++;
        while (!t[b]) b--;
        for (int i = max(a, p - 60); i < p; i++) putchar('0' + t[i]);
        printf("[A]");
        for (int i = p; i <= min(b, p + 100); i++) putchar('0' + t[i]);
        puts("");
      }
      auto &c = count[k];
      if (!c.first++) c.second = n;
    }
    int r = t[p];
    if (Q[q][r] < 0) { printf("halts at step %lld\n", n); return 0; }
    t[p] = W[q][r]; p += M[q][r]; q = Q[q][r];
    lo = min(lo, p); hi = max(hi, p);
    if (p < 64 || p > S - 200) { printf("tape too short at step %lld\n", n); return 1; }
  }
  printf("%lld left tapes tested for the words, %lld have one\n", tested, dirty);
  for (auto &c : count) printf("%-12s %12lld times, first at step %lld\n", c.first.c_str(), c.second.first, c.second.second);
}
