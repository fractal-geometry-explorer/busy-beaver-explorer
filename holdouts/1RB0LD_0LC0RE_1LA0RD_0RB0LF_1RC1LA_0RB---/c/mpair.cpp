// A pair of patterns for the two sides of the tape at an event (`Ev` of lean/StageReduction.lean), tested, not proved.
// Mirrored table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---.
//
// Left tape, read away from the event cell: none of the 9 words of WORDS.
// Right tape: 0, then in blocks a = 00, b = 01, c = 10, d = 11 (blank after the end)
//   (ac|cc)* d Q ( P c d Q | P b Q | Z d Q )* END      Q = (ab|bb)* b, P = (ca|cc)*, Z = (ac|cc)(ac|cc)*
//   END = c a c c | a c a c c | nothing, and then the last item is `d abb` or `b abb`.
//
// part 1: the run from blank tape: at how many events is each side in its pattern?
// part 2: random members, left and right drawn independently: does one halt, and does it come back to the pair?
//
// g++ -O2 -o mpair c/mpair.cpp && ./mpair STEPS MEMBERS LIMIT
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
typedef long long ll;
using std::string;

const int W[12] = {1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0}, D[12] = {1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 0},
          Q[12] = {1, 4, 2, 4, 0, 3, 0, 1, 2, 5, 2, 0};
const char *WORDS[] = {"111", "11000", "00011", "00001", "110011", "0001000", "1101011", "00010011", "11001000"};
const int S = 1 << 16;
char t[S];

bool leftOK(int j, int lo) {
  for (; j >= lo - 8; j--)
    for (auto w : WORDS) {
      int i = 0;
      while (w[i] && t[j - i] == w[i] - '0') i++;
      if (!w[i]) return false;
    }
  return true;
}

// The grammar as an automaton on blocks; states are bits.  z: digits before the first d, q: digits of Q, f: after the
// closing b of Q, p: after digits of P, y: after digits of Z, e, g: ends, l: the last item, E: blank from here.
enum { z, z1, q, q1, f, p, p1, pc, y, yy, e0, e1, e2, e3, l0, l1, l2, E };
struct Edge { int from; char block; int to; };
const Edge EDGES[] = {
    {z, 'a', z1}, {z, 'c', z1}, {z1, 'c', z}, {z, 'd', q}, {q, 'a', q1}, {q, 'b', q1}, {q1, 'b', q}, {q, 'b', f},
    {f, 'c', p1}, {p, 'c', p1}, {p1, 'a', p}, {p1, 'c', p}, {f, 'c', pc}, {p, 'c', pc}, {pc, 'd', q}, {f, 'b', q},
    {p, 'b', q}, {f, 'a', yy}, {f, 'c', yy}, {yy, 'c', y}, {y, 'a', yy}, {y, 'c', yy}, {y, 'd', q},
    {f, 'c', e1}, {f, 'a', e0}, {e0, 'c', e1}, {e1, 'a', e2}, {e2, 'c', e3}, {e3, 'c', E},
    {z, 'd', l0}, {y, 'd', l0}, {pc, 'd', l0}, {f, 'b', l0}, {p, 'b', l0}, {l0, 'a', l1}, {l1, 'b', l2}, {l2, 'b', E}};

bool rightOK(int j, int hi) {  // j: the event cell
  if (t[j]) return false;
  unsigned s = 1u << z;
  for (j++; j <= hi + 1 && s; j += 2) {
    char b = 'a' + 2 * t[j] + t[j + 1];
    unsigned n = b == 'a' ? s & 1u << E : 0;
    for (auto &x : EDGES) if (s >> x.from & 1 && x.block == b) n |= 1u << x.to;
    s = n;
  }
  return s >> E & 1;
}

bool event(int j) {  // A on cell j is an event: 0 on it and left of it, then Z* 11 Q* 01
  static const int ld[9][2] = {{1, 2}, {3, 10}, {3, 5}, {10, 4}, {0, 10}, {6, 10}, {7, 9}, {8, 10}, {10, 5}};
  if (t[j] || t[j - 1]) return false;
  int s = 0;
  while (s < 9) s = ld[s][(int)t[++j]];
  return s == 9;
}

std::mt19937_64 rng(1);
string digits(const char *x, const char *y) {
  static const int len[] = {0, 1, 2, 3, 5, 8, 12};
  string s;
  double u = (rng() % 1001) / 1000.;
  for (int i = len[rng() % 7]; i > 0; i--) s += (rng() % 1000) / 1000. < u ? x : y;
  return s;
}
string right() {
  string s = digits("ac", "cc") + "d", c;
  auto Qw = [] { return digits("ab", "bb") + "b"; };
  auto Pw = [] { return digits("ca", "cc"); };
  auto Zw = [] { return (rng() & 1 ? "ac" : "cc") + digits("ac", "cc"); };
  s += Qw();
  for (int i = rng() % 5; i > 0; i--) {
    int k = rng() % 4;
    s += (k < 2 ? Pw() + "cd" : k == 2 ? Pw() + "b" : Zw() + "d") + Qw();
  }
  switch (rng() % 5) {
    case 0: s += "cacc"; break;
    case 1: s += "acacc"; break;
    case 2: s += Pw() + "cdabb"; break;
    case 3: s += Pw() + "babb"; break;
    case 4: s += Zw() + "dabb"; break;
  }
  string r = "0";
  for (char b : s) r += b == 'a' ? "00" : b == 'b' ? "01" : b == 'c' ? "10" : "11";
  return r;
}

int main(int argc, char **argv) {
  ll steps = argc > 1 ? atoll(argv[1]) : 100000000, members = argc > 2 ? atoll(argv[2]) : 100000,
     limit = argc > 3 ? atoll(argv[3]) : 200000;
  int p = S / 2, st = 1, lo = p, hi = p;
  ll ev = 0, okL = 0, okR = 0, both = 0, lastR = -1;
  for (ll n = 0; n < steps; n++) {
    if (st == 0 && n >= 44 && event(p) && (n < 1000000 || rng() % 64 == 0)) {
      bool a = leftOK(p - 1, lo), b = rightOK(p, hi);
      ev++, okL += a, okR += b, both += a && b;
      if (!b) lastR = n;
    }
    int k = 2 * st + t[p];
    if (k == 11) { printf("halt at step %lld\n", n); return 0; }
    t[p] = W[k], p += D[k], st = Q[k];
    if (p < lo) lo = p;
    if (p > hi) hi = p;
  }
  printf("run: %lld steps, %lld events tested (all in the first 10^6 steps, 1 in 64 later)\n", steps, ev);
  printf("  left in the pattern %lld, right %lld, both %lld; last event with the right side outside: step %lld\n", okL,
         okR, both, lastR);
  ll halts = 0, none = 0, longest = 0;
  for (ll i = 0; i < members; i++) {
    string r = right();
    memset(t, 0, S);
    p = S / 2, lo = p - 1;
    for (int n = rng() % 60, j = 1; j <= n; j++) {  // cell by cell away from the event cell, no word
      t[p - 1 - j] = rng() & 1, lo = p - 1 - j;
      for (int c = 0; c < 2; c++) {
        bool bad = false;
        for (auto w : WORDS) {
          int L = strlen(w), m = 0;
          while (m < L && lo + L - 1 - m <= p - 1 && t[lo + L - 1 - m] == w[m] - '0') m++;
          bad |= m == L;
        }
        if (!bad) break;
        t[lo] ^= 1;
      }
    }
    if (!leftOK(p - 1, lo)) { i--; continue; }  // the end does not fit the blank tape: draw again
    for (size_t j = 0; j < r.size(); j++) t[p + j] = r[j] - '0';
    hi = p + r.size();
    if (!rightOK(p, hi)) { printf("generator and test disagree: %s\n", r.c_str()); return 1; }
    st = 0;
    bool back = false, halt = false;
    for (ll n = 0; n < limit; n++) {
      if (n && st == 0 && event(p) && leftOK(p - 1, lo) && rightOK(p, hi)) {
        back = true, longest = std::max(longest, n);
        break;
      }
      int k = 2 * st + t[p];
      if (k == 11) { halt = true; break; }
      t[p] = W[k], p += D[k], st = Q[k];
      if (p < lo) lo = p;
      if (p > hi) hi = p;
    }
    halts += halt, none += !back && !halt;
  }
  printf("members: %lld drawn, %lld halt, %lld neither halt nor come back within %lld steps, longest way back %lld\n",
         members, halts, none, limit, longest);
}
