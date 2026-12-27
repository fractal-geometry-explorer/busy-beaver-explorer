// Several steps of a map with two stretching branches from one table lookup.
//
// The map acts on (t, u, S): a tag bit t, a coordinate u and a size S that changes by a few units a step. Up to small
// constants its two branches are x -> alpha x - beta on x = u / S:
//   grow   u -> (GU u + c) / P      with c, the change of S and the new tag fixed by (t, u mod P)
//   drain  u -> DU u - DS S + c     with c, the change of S and the new tag fixed by t
// A word is a sequence of branches. The words of at most G grows and D drains cut [0, 1] into intervals, so the leading
// binary digits of x choose the word (a digit block that meets a cut is left to M::one, one exact step). Along a word with
// g grows all the divisions leave no remainder iff al u - be S + c = 0 mod P^g, and because al is prime to P the constants
// depend only on V = u + la S mod P^g with la = -be / al. With V = MU Q + rho, MU = P^G, the word is
//   u' = al Q + ga S + const(rho, t).
// The table holds const, the change of S, the count and the new tag, and it is filled by running the word on three examples.
//
// A map M gives P, G, D, GU, DU, DS, the two branches on x (isGrow, growX, drainX), grow(t, u mod P, c, dS, n),
// drain(t, c, dS, n), and one(): a single exact step, false within a few units of the cut, where a halt can lie.
// n counts what the hunt counts (passes, walls).
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

namespace branchmap {
typedef int64_t I;
typedef uint64_t U;
typedef unsigned __int128 W;
struct State { int t; I u, S, n; };

template <class M> class Engine {
  static constexpr int DIGITS = 14, CUT = 255;
  static constexpr U SMALL = 1ull << 40;  // below this size a few units, or the drift of S while K is kept, are not small against eps
  struct Affine { U al, ga, la, pad; };
  std::vector<std::string> words;
  std::vector<uint32_t> table;
  Affine affine[CUT];
  uint8_t wordOf[(1 << DIGITS) + 1];
  U MU = 1, inv;
  int shift;

  int wordAt(double x) {
    std::string s;
    for (int g = 0, d = 0; g < M::G && d < M::D;) {
      if (M::isGrow(x)) { s += 'G'; g++; x = M::growX(x); } else { s += 'D'; d++; x = M::drainX(x); } }
    for (size_t i = 0; i < words.size(); i++) if (words[i] == s) return i;
    words.push_back(s);
    return words.size() - 1; }

  static void need(bool ok, const char *what) { if (!ok) { fprintf(stderr, "branchmap: %s\n", what); exit(3); } }

  void fill(int w) {
    I al = 1, be = 0, den = 1, la = 0;  // u' = (al u - be S + c) / den
    for (char b : words[w]) if (b == 'G') { al *= M::GU; be *= M::GU; den *= M::P; } else { al *= M::DU; be = M::DU * be + M::DS * den; }
    while ((al * la + be) % den) la++;
    const I ga = -(al * la + be) / den, alMU = al * ((I)MU / den);
    affine[w] = {(U)alMU, (U)ga, (U)la, 0};
    for (I rho = 0; rho < (I)MU; rho++) for (int t0 = 0; t0 < 2; t0++) for (I S0 : {1000000, 1000003, 77777778}) {
      const I Q = 1000000000;
      I u = rho + (I)MU * Q - la * S0, S = S0; int t = t0, n = 0;
      for (char b : words[w]) { int c, dS, k;
        if (b == 'G') { M::grow(t, u % M::P, c, dS, k); need((M::GU * u + c) % M::P == 0, "a division leaves a remainder"); u = (M::GU * u + c) / M::P; }
        else { M::drain(t, c, dS, k); u = M::DU * u - M::DS * S + c; }
        S += dS; n += k; }
      const I c = u - alMU * Q - ga * S0 + 4096, dS = S - S0 + 8;
      need(c >= 0 && c < 1 << 21 && dS >= 0 && dS < 64 && n < 16, "a table entry is out of range");
      const uint32_t e = (uint32_t)c << 11 | dS << 5 | n << 1 | t;
      uint32_t &x = table[(w * MU + rho) * 2 + t0];
      need(S0 == 1000000 || x == e, "a word is not affine");
      x = e; } }

 public:
  Engine() {
    for (int i = 0; i < M::G; i++) MU *= M::P;
    shift = 127 - __builtin_clzll(MU - 1);
    inv = (U)(((W)1 << shift) / MU) + 1;  // (V * inv) >> shift = V / MU for V < 2^62
    const double B = 1 << DIGITS, eps = 1e-6;
    for (int b = 0; b <= B; b++) { const double lo = b / B - eps, hi = (b + 1) / B + eps;
      if (lo < 0 || hi > 1) { wordOf[b] = CUT; continue; }
      const int w = wordAt(lo); wordOf[b] = w == wordAt(hi) ? w : CUT; }
    need(words.size() < CUT, "too many words");
    table.resize(words.size() * MU * 2);
    for (size_t w = 0; w < words.size(); w++) fill(w); }

  // Runs until n >= until (true; the last steps are single ones) or until M::one refuses a step (false).
  bool run(State &s, I until) const {
    while (s.n < until) {
      const I steps = s.S < (I)SMALL ? 0 : std::min<I>(1 << 14, (until - s.n) / 16);  // a word counts at most 15
      if (!steps) { if (!M::one(s)) return false; continue; }
      const U K = (U)(((W)1 << (64 + DIGITS)) / (U)s.S);  // S moves by less than 2^20 before K is renewed: 2^20 / SMALL < eps
      U u = s.u, S = s.S, t = s.t, n = s.n; bool cut = false;
      for (I i = 0; i < steps; i++) {
        const uint32_t w = wordOf[(U)(((W)u * K) >> 64)];
        if (__builtin_expect(w == CUT, 0)) { cut = true; break; }
        const Affine &a = affine[w];
        const U V = u + a.la * S, Q = (U)(((W)V * inv) >> shift);
        const uint32_t e = table[(w * MU + (V - MU * Q)) * 2 + t];
        u = a.al * Q + a.ga * S + (e >> 11) - 4096; S += (e >> 5 & 63) - (U)8; n += e >> 1 & 15; t = e & 1; }
      s = {(int)t, (I)u, (I)S, (I)n};
      if (cut && !M::one(s)) return false; }
    return true; } };
}  // namespace branchmap
