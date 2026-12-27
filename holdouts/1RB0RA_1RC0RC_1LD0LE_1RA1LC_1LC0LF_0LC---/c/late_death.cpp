// How many rounds after an arbitrary start word can the round map break down?  The rules are formulas() of py/roundmap.py.
// A word breaks down when a V gets no C-call; delta (the deficit of the README) reaches 1 there.
//
//   late_death follow WORD                         the rounds of one word: tokens, delta at the end, the word
//   late_death all L                               every word of exactly L tokens that never goes below height 0
//   late_death search D SECONDS SEED MAXLEN ITER   simulated annealing on the start word: the largest delta after D rounds
//   late_death repeat D SECONDS SEED MAXREP [X]    the same for long start words a x^n b with n <= MAXREP; X: the first x of
//                                                  every run (random without it)
//   late_death patterns L [PART PARTS]             every balanced pattern x of L tokens, repeated: what one copy loses in
//                                                  each round, as long as the copies have no gain
//   late_death fate L [PART PARTS]                 the same patterns: after how many rounds the copies gain or become (VK)^m
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
typedef vector<unsigned char> Word;                       // 0 = V, 1 = K, 2 = Q, read from the head
enum { OK, DEAD, NO_DECODE, TOO_BIG };

static double stretch_loss;                               // what the last round lost in front of its first gain
static vector<unsigned char> gains_at;                    // which tokens gained in the last round

static int next_round(const Word &u, Word &out, double &delta) {
  static vector<unsigned char> mid, mode, cell;
  mid.clear(); cell = {1, 1, 0}; out.clear(); delta = 0;
  int h = 0;
  for (int t : u) h += t ? -1 : 1;
  size_t padded = u.size() + max(h, 0);
  u128 x = 0;                                             // D-units
  for (size_t i = 0; i < padded || x; i++) {
    int t = i < u.size() ? u[i] : 1;
    if (i > 3000 || x >> 125) return TOO_BIG;
    if (t == 0) { mid.push_back(0); x = 2 * x + 1; }
    else if (t == 1) { mid.push_back(x & 1 ? 2 : 1); x >>= 1; }
    else { mid.push_back(x & 1 ? 1 : 2); x = (x + 1) >> 1; }
  }
  size_t N = mid.size();
  mode.assign(N + 1, 0);                                  // 1 = answers B
  for (size_t i = N; i-- > 0;) mode[i] = mid[i] == 2 && !mode[i + 1];
  gains_at.clear();
  for (size_t i = 0; i < padded; i++) gains_at.push_back(mid[i] && mode[i + 1]);
  u128 n = 2;                                             // C-calls
  int gains = 0, height = 0;
  stretch_loss = 0;
  for (size_t i = 0;; i++) {
    int t = i < N ? mid[i] : 1, left = i < N ? mode[i + 1] : 0;
    if (i == padded) delta = 1 - (double)ldexpl((long double)n * (i < N && mode[i] ? 2 : 1), -(1 + 3 * gains));
    if (i >= N && !n) break;
    if (n >> 124 || i > 3500) return TOO_BIG;
    auto put = [&](initializer_list<int> w) { for (int b : w) cell.push_back(b); };
    if (!gains && !(t && left)) {
      if (t == 0 ? left && !(n & 1) : t == 1 && (n & 1)) stretch_loss += ldexp(1., -(1 + height));
      height += t ? -1 : 1;
    }
    if (t == 0) {
      if (!n) { delta = 1; return DEAD; }
      if (!left) { put({0, 1, 1, 0}); n *= 2; }
      else { put({0, !(n & 1), 0, 1}); n = 1 + 2 * ((n - 1) / 2); }
    } else if (t == 1) {
      if (!left) { put({0, (int)(n & 1)}); n >>= 1; }
      else { put({0, n != 0}); n = n ? 2 * n - 2 : 0; gains++; }
    } else {
      if (!left) put({1, 0});
      else { put({n == 0, n != 0}); n = n ? 2 * n - 1 : 0; gains++; }
    }
  }
  while (!cell.empty() && !cell.back()) cell.pop_back();
  size_t end = cell.size();
  cell.insert(cell.end(), 4, 0);
  for (size_t i = 0; i < end;) {
    if (cell[i] && cell[i + 1]) { if (cell[i + 2] || cell[i + 3]) return NO_DECODE; out.push_back(0); i += 4; }
    else if (cell[i + 1]) return NO_DECODE;
    else { out.push_back(cell[i] ? 2 : 1); i += 2; }
  }
  return OK;
}

static string text(const Word &u) { string s; for (int t : u) s += "VKQ"[t]; return s; }
static Word word(const char *p) { Word u; for (; *p; p++) u.push_back(*p == 'V' ? 0 : *p == 'K' ? 1 : 2); return u; }

// delta after D rounds (2 if that round breaks down, -1 if an earlier one does)
static double score(const Word &w, int D) {
  int h = 0;
  for (int t : w) if ((h += t ? -1 : 1) < 0) return -1;
  Word u = w, v;
  double delta;
  for (int d = 0;; d++) {
    int r = next_round(u, v, delta);
    if (d == D) return r == DEAD ? 2 : r == OK ? delta : -1;
    if (r != OK) return -1;
    u.swap(v);
  }
}

static long total, dead[6], other;
static void every(Word &w, size_t i, int h) {
  if (i == w.size()) {
    Word u = w, v;
    double delta;
    total++;
    for (int d = 0; d < 6; d++) {
      int r = next_round(u, v, delta);
      if (r == DEAD) { dead[d]++; if (d > 2) printf("round %d: %s\n", d, text(w).c_str()); }
      if (r == NO_DECODE || r == TOO_BIG) other++;
      if (r != OK) return;
      u.swap(v);
    }
    return;
  }
  w[i] = 0; every(w, i + 1, h + 1);
  if (h) for (int t : {1, 2}) { w[i] = t; every(w, i + 1, h - 1); }
}

static void search(int D, double seconds, int seed, size_t maxlen, int iter) {
  mt19937_64 g(seed);
  auto U = [&] { return (g() >> 11) * 0x1p-53; };
  auto t0 = chrono::steady_clock::now();
  auto left = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count() < seconds; };
  double best = 0;
  size_t shortest = maxlen + 1;
  long runs = 0, hits = 0;
  while (left()) {
    runs++;
    Word u;
    int n = 10 + g() % (maxlen - 10), h = 0;
    for (int i = 0; i < n; i++) { int t = h == 0 || U() < .52 ? 0 : 1 + g() % 2; h += t ? -1 : 1; u.push_back(t); }
    double s = score(u, D);
    for (int k = 0; k < iter && (k % 256 || left()); k++) {
      Word w = u;
      for (int ops = 1 + (g() % 3 == 0) + (g() % 6 == 0); ops--;) {
        double o = U();
        size_t i = g() % (w.size() + 1), len = 1 + g() % 6;
        if (o < .4) { if (i < w.size()) w[i] = g() % 3; }
        else if (o < .6) { if (w.size() < maxlen) w.insert(w.begin() + i, g() % 3); }
        else if (o < .75) { if (i < w.size() && w.size() > 2) w.erase(w.begin() + i); }
        else if (o < .9) { if (i < w.size()) swap(w[i], w[g() % w.size()]); }
        else if (i + len < w.size() && w.size() + len <= maxlen) { Word q(w.begin() + i, w.begin() + i + len); w.insert(w.begin() + i, q.begin(), q.end()); }
      }
      double z = score(w, D), heat = .05 * (1 - (double)k / iter) + 1e-4;
      if (z >= s || (z >= 0 && U() < exp((z - s) / heat))) { u = w; s = z; }
      if (z > best) { best = z; if (z < 2) printf("%.6f %s\n", z, text(w).c_str()); }
      if (z == 2) {
        hits++;
        if (w.size() < shortest) { shortest = w.size(); printf("breaks down after %d rounds, %zu tokens: %s\n", D, shortest, text(w).c_str()); }
        break;
      }
    }
  }
  printf("%d rounds: %ld runs, %ld break down, largest delta below 1 or 2 for a breakdown: %.6f\n", D, runs, hits, best);
}

// Start words of the form a x^n b: long, but with few parts to choose.
struct Repeat { Word a, x, b; int n; };

static Word expand(const Repeat &q) {
  Word w = q.a;
  for (int i = 0; i < q.n; i++) w.insert(w.end(), q.x.begin(), q.x.end());
  w.insert(w.end(), q.b.begin(), q.b.end());
  return w;
}

static void search_repeat(int D, double seconds, int seed, int maxrep, const Word &x) {
  const int iter = 40000;
  mt19937_64 g(seed);
  auto U = [&] { return (g() >> 11) * 0x1p-53; };
  auto t0 = chrono::steady_clock::now();
  auto left = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count() < seconds; };
  auto change = [&](Word &w, size_t shortest, size_t longest) {
    double o = U();
    if (w.empty() || (o < .2 && w.size() < longest)) { w.insert(w.begin() + g() % (w.size() + 1), g() % 3); return; }
    size_t i = g() % w.size();
    if (o < .6) w[i] = g() % 3;
    else if (o < .8) swap(w[i], w[g() % w.size()]);
    else if (w.size() > shortest) w.erase(w.begin() + i);
  };
  double best = 0;
  long runs = 0, hits = 0;
  while (left()) {
    runs++;
    Repeat u{Word(2 + g() % 3, 0), x, {}, 1 + (int)(g() % maxrep)};
    for (int i = 0, pairs = x.empty() ? 4 + g() % 9 : 0; i < pairs; i++) {   // as many V as K and Q, never below the start
      size_t v = g() % (u.x.size() + 1);
      u.x.insert(u.x.begin() + v, 1 + g() % 2);
      u.x.insert(u.x.begin() + g() % (v + 1), 0);
    }
    double s = score(expand(u), D);
    for (int k = 0; k < iter && (k % 64 || left()); k++) {
      Repeat w = u;
      for (int ops = 1 + g() % 2; ops--;) {
        double o = U();
        if (o < .3) change(w.x, 2, 44);
        else if (o < .6) change(w.a, 0, 14);
        else if (o < .8) change(w.b, 0, 40);
        else w.n = max(1, min(maxrep, w.n + (int)(g() % 7) - 3));
      }
      double z = score(expand(w), D), heat = .02 * (1 - (double)k / iter) + 1e-4;
      if (z >= s || (z >= 0 && U() < exp((z - s) / heat))) { u = w; s = z; }
      if (z > best || z == 2) {
        printf("%.6f %s(%s)^%d%s%s\n", z, text(w.a).c_str(), text(w.x).c_str(), w.n, text(w.b).c_str(), z == 2 ? "  breaks down" : "");
        fflush(stdout);
        best = max(best, z);
      }
      if (z == 2) { hits++; break; }
    }
  }
  printf("%d rounds: %ld runs, %ld break down, largest delta below 1 or 2 for a breakdown: %.6f\n", D, runs, hits, best);
}

// Loss per copy of x in rounds 0, 1, ...: the difference between 24 and 12 copies in a row, at height 14, in units of
// 2^-15 (one call at the height of the copies).  A copy with a gain loses nothing here, since only the loss in front of the first gain counts.
static vector<double> loss_per_copy(const Word &x) {
  const int copies = 12, height = 14, rounds = 9;
  vector<double> z[2], out;
  for (int k = 0; k < 2; k++) {
    Word u(height, 0), v;
    for (int i = 0; i < copies * (k + 1); i++) u.insert(u.end(), x.begin(), x.end());
    u.insert(u.end(), height, 2);
    double delta;
    for (int d = 0; d < rounds && next_round(u, v, delta) == OK; d++) { z[k].push_back(ldexp(stretch_loss, height + 1) / copies); u.swap(v); }
  }
  for (size_t d = 0; d < min(z[0].size(), z[1].size()); d++) {
    double s = z[1][d] - z[0][d];
    out.push_back(s < .02 ? 0 : s);                       // smaller values come from the two ends of the word
  }
  return out;
}

// The first round in which the middle fifth of many copies of x has a gain (then gain = true) or is V, K, V, K, ...
// -1 if neither happens within 40 rounds, or if the word breaks down or gets too big first.
static int rounds_to_fate(const Word &x, bool &gain) {
  const int height = 26, copies = max(12, 200 / (int)x.size());
  Word u(height, 0), v;
  for (int i = 0; i < copies; i++) u.insert(u.end(), x.begin(), x.end());
  u.insert(u.end(), height, 2);
  double delta;
  for (int d = 0; d < 40; d++, u.swap(v)) {
    int r = next_round(u, v, delta);
    size_t from = gains_at.size() * 2 / 5, to = gains_at.size() * 3 / 5;
    gain = any_of(gains_at.begin() + from, gains_at.begin() + to, [](int g) { return g; });
    bool plain = true;
    for (size_t i = from; i < to; i++) plain = plain && u[i] + u[i + 1] == 1;
    if (gain || plain) return d;
    if (r != OK) break;
  }
  return -1;
}

static void fates(Word &w, size_t L, int h, int part, int parts, long &index, map<pair<int, bool>, pair<long, string>> &found) {
  if (w.size() == L) {
    if (index++ % parts != part) return;
    bool gain = false;
    int d = rounds_to_fate(w, gain);
    auto &f = found[{d, gain}];
    if (!f.first++) f.second = text(w);
    return;
  }
  if (h < (int)(L - w.size())) { w.push_back(0); fates(w, L, h + 1, part, parts, index, found); w.pop_back(); }
  if (h) for (int t : {1, 2}) { w.push_back(t); fates(w, L, h - 1, part, parts, index, found); w.pop_back(); }
}

struct PatternCount { long patterns = 0; double ratio = 0; string best; };

static void patterns(Word &w, size_t L, int h, int part, int parts, long &index, map<int, PatternCount> &found) {
  if (w.size() == L) {
    if (index++ % parts != part) return;
    vector<double> loss = loss_per_copy(w);
    double before = loss.empty() ? 0 : loss[0];
    for (size_t d = 1; d < loss.size(); before = max(before, loss[d++])) {
      if (!loss[d]) continue;
      PatternCount &c = found[d];
      c.patterns++;
      if (before && loss[d] / before > c.ratio) { c.ratio = loss[d] / before; c.best = text(w); }
    }
    return;
  }
  if (h < (int)(L - w.size())) { w.push_back(0); patterns(w, L, h + 1, part, parts, index, found); w.pop_back(); }
  if (h) for (int t : {1, 2}) { w.push_back(t); patterns(w, L, h - 1, part, parts, index, found); w.pop_back(); }
}

int main(int c, char **v) {
  string cmd = c > 1 ? v[1] : "";
  if (cmd == "follow" && c == 3) {
    Word u = word(v[2]), w;
    double delta;
    for (int d = 0, r = OK; r == OK && d < 12; d++) {
      r = next_round(u, w, delta);
      printf("round %d: %zu tokens, delta %.6f%s\n  %s\n", d, u.size(), delta,
             r == DEAD ? ", breaks down" : r == OK ? "" : ", stopped", text(u).c_str());
      u.swap(w);
    }
  } else if (cmd == "all" && c == 3) {
    Word w(atoi(v[2]));
    every(w, 0, 0);
    printf("%ld words; break down at round 0: %ld, 1: %ld, 2: %ld, 3: %ld, 4: %ld, 5: %ld; no decode or too big: %ld\n",
           total, dead[0], dead[1], dead[2], dead[3], dead[4], dead[5], other);
  } else if (cmd == "search" && c == 7) search(atoi(v[2]), atof(v[3]), atoi(v[4]), atoi(v[5]), atoi(v[6]));
  else if (cmd == "repeat" && (c == 6 || c == 7)) search_repeat(atoi(v[2]), atof(v[3]), atoi(v[4]), atoi(v[5]), word(c == 7 ? v[6] : ""));
  else if (cmd == "patterns" && (c == 3 || c == 5)) {
    Word w;
    long index = 0;
    map<int, PatternCount> found;
    patterns(w, atoi(v[2]), 0, c == 5 ? atoi(v[3]) : 0, c == 5 ? atoi(v[4]) : 1, index, found);
    for (auto &[d, f] : found)
      printf("round %d: %ld patterns lose, at most %.4f of the largest earlier loss: %s\n", d, f.patterns, f.ratio, f.best.c_str());
  } else if (cmd == "fate" && (c == 3 || c == 5)) {
    Word w;
    long index = 0;
    map<pair<int, bool>, pair<long, string>> found;
    fates(w, atoi(v[2]), 0, c == 5 ? atoi(v[3]) : 0, c == 5 ? atoi(v[4]) : 1, index, found);
    for (auto &[key, f] : found)
      printf("round %d %s: %ld patterns, such as %s\n", key.first, key.first < 0 ? "neither" : key.second ? "gain" : "VK", f.first, f.second.c_str());
  } else puts("late_death follow WORD | all L | search D SECONDS SEED MAXLEN ITER | repeat D SECONDS SEED MAXREP [X] | patterns L [PART PARTS] | fate L [PART PARTS]");
}
