// How much of the run from blank tape do the proved rules of lean/Rebuild.lean, lean/Ends.lean and lean/Chain.lean
// cover? At each canonical visit (state A at the left end, tape P X) a rule that fits X is chosen and its result is
// predicted; the direct run goes on until the tape is the predicted one.  A prediction that is never met is reported.
// usage: cover STEPS [LIST]   (LIST > 0: print the start of up to LIST tapes that no rule fits)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef vector<int> Words;  // k stands for 1^k 0

static const int WR[6][2] = {{1, 0}, {1, 0}, {-1, 1}, {1, 1}, {1, 0}, {0, 1}};
static const int MV[6][2] = {{1, 1}, {-1, -1}, {0, -1}, {-1, -1}, {1, -1}, {1, -1}};
static const int NX[6][2] = {{1, 4}, {2, 4}, {-1, 3}, {4, 1}, {0, 5}, {3, 0}};

static const Words JUNK[12] = {{6, 4, 0, 0, 5}, {0, 0, 5, 6, 5},     {6, 4},       {0, 0, 5},  {6, 4, 4}, {},
                               {6, 4},          {0, 0, 10, 0, 0, 5}, {4, 8, 5, 5}, {0, 0, 10}, {0, 0, 5}, {0, 0, 20}};
static const int LOSE[12] = {3, 3, 4, 5, 2, 1, 1, 5, 3, 3, 2, 2};
static const int GAIN[12] = {10, 10, 45, 55, 10, 25, 10, 35, 20, 30, 25, 15};
static const int NEED[12] = {4, 4, 9, 11, 2, 5, 2, 7, 4, 6, 5, 3};

// The tables `ends` and `direct` of lean/Ends.lean.
struct Last {
  int need, a;
  Words J;
  int out, be;
};
struct End {
  Words sep;
  int r, a, cut;
  Last last[2];
};
struct Direct {
  Words sep;
  int r, a, b;
  Words J;
  int cut;
};
static const End ENDS[] = {{{4}, 2, 4, 2, {{2, 2, {0, 0, 15}, 2, 10}, {2, 2, {0, 0, 15, 0, 0, 10}, 1, 10}}},
                           {{4}, 3, 4, 2, {{6, 4, {0, 0, 10}, 2, 30}, {11, 3, {0, 0, 5}, 6, 55}}},
                           {{4}, 5, 4, 2, {{9, 2, {4, 0, 0, 5, 0, 0, 5}, 4, 45}, {5, 3, {0, 0, 5, 6, 10}, 2, 25}}},
                           {{4, 6}, 0, 3, 2, {{6, 1, {4, 6, 11}, 3, 30}, {5, 3, {4, 0, 0, 5, 0, 0, 5}, 2, 25}}},
                           {{4, 6}, 3, 2, 3, {{2, 1, {0, 0, 10}, 2, 10}, {2, 1, {0, 0, 10, 0, 0, 10}, 1, 10}}},
                           {{4, 6}, 4, 3, 3, {{6, 4, {0, 0, 5}, 2, 30}, {8, 1, {4, 4, 0, 0, 5}, 5, 40}}},
                           {{4, 6, 6}, 1, 1, 3, {{3, 1, {4, 0, 0, 5}, 2, 15}, {2, 1, {4, 6, 11}, 1, 10}}},
                           {{4, 6, 6}, 4, 1, 4, {{2, 1, {0, 0, 5}, 2, 10}, {2, 1, {0, 0, 5, 0, 0, 10}, 1, 10}}},
                           {{4, 6, 6}, 5, 1, 4, {{3, 1, {4, 4, 0, 0, 5}, 1, 15}, {2, 1, {4, 0, 0, 8, 5}, 1, 10}}},
                           {{4, 4}, 0, 3, 1, {{1, 2, {0, 0, 15}, 2, 5}, {2, 2, {0, 0, 15, 6, 0, 0, 5}, 1, 10}}},
                           {{4, 4}, 2, 3, 2, {{1, 2, {0, 0, 18}, 1, 5}, {2, 2, {0, 0, 18, 0, 0, 5}, 1, 10}}},
                           {{4, 4}, 3, 1, 2, {{1, 1, {0, 0, 13, 5}, 0, 5}, {5, 2, {0, 0, 5}, 3, 25}}},
                           {{4, 4}, 4, 3, 2, {{1, 2, {0, 0, 15, 6, 4}, 0, 5}, {3, 2, {0, 0, 15, 0, 0, 5}, 2, 15}}},
                           {{4, 4}, 5, 1, 2, {{3, 0, {}, 5, 15}, {2, 2, {0, 0, 15}, 1, 10}}},
                           {{4, 4, 6}, 0, 1, 2, {{2, 0, {}, 5, 10}, {2, 3, {0, 0, 10}, 1, 10}}},
                           {{4, 4, 6}, 1, 1, 2, {{1, 1, {0, 0, 10}, 2, 5}, {2, 1, {0, 0, 10, 6, 0, 0, 5}, 1, 10}}},
                           {{4, 4, 6}, 3, 1, 3, {{1, 1, {0, 0, 13}, 1, 5}, {2, 1, {0, 0, 13, 0, 0, 5}, 1, 10}}},
                           {{4, 4, 6}, 4, 1, 3, {{1, 2, {0, 0, 8, 5}, 0, 5}, {2, 3, {4, 5}, 1, 10}}},
                           {{4, 4, 6}, 5, 1, 3, {{1, 1, {0, 0, 10, 6, 4}, 0, 5}, {3, 1, {0, 0, 10, 0, 0, 5}, 2, 15}}},
                           {{4, 4, 6, 6}, 0, 1, 3, {{1, 2, {0, 0, 5, 6, 4}, 0, 5}, {3, 2, {0, 0, 5, 0, 0, 5}, 2, 15}}},
                           {{4, 4, 6, 6}, 1, 1, 3, {{1, 0, {}, 5, 5}, {2, 4, {0, 0, 5}, 1, 10}}},
                           {{4, 4, 6, 6}, 2, 1, 3, {{1, 2, {0, 0, 5}, 2, 5}, {2, 2, {0, 0, 5, 6, 0, 0, 5}, 1, 10}}},
                           {{4, 4, 6, 6}, 4, 1, 4, {{1, 2, {0, 0, 8}, 1, 5}, {2, 2, {0, 0, 8, 0, 0, 5}, 1, 10}}}};
static const Direct DIRECT[] = {{{4}, 0, 3, 2, {0, 0, 15, 6}, 1},
                                {{4}, 1, 3, 2, {0, 0, 15, 0, 0}, 2},
                                {{4}, 4, 3, 2, {0, 0, 15, 4}, 2},
                                {{4, 6}, 1, 2, 2, {0, 0, 10, 6}, 2},
                                {{4, 6}, 2, 2, 2, {0, 0, 10, 0, 0}, 3},
                                {{4, 6}, 5, 2, 2, {0, 0, 10, 4}, 3},
                                {{4, 6, 6}, 0, 1, 2, {0, 0, 5, 4}, 3},
                                {{4, 6, 6}, 2, 1, 2, {0, 0, 5, 6}, 3},
                                {{4, 6, 6}, 3, 1, 2, {0, 0, 5, 0, 0}, 4},
                                {{4, 4}, 1, 3, 2, {0, 0, 15, 0, 0, 10}, 1},
                                {{4, 4, 6}, 2, 2, 2, {0, 0, 10, 0, 0, 10}, 2},
                                {{4, 4, 6, 6}, 3, 1, 2, {0, 0, 5, 0, 0, 10}, 3},
                                {{4, 4, 6, 6}, 5, 1, 3, {9}, 4}};

static int count(const Words& x, size_t i, int k) {
  int n = 0;
  while (i + n < x.size() && x[i + n] == k) n++;
  return n;
}
static int at(const Words& x, size_t i) { return i < x.size() ? x[i] : 0; }

// The rule that fits x (0: none) and its result.
static int rule(const Words& x, Words& y) {
  y.clear();
  int a = count(x, 0, 6);
  size_t i = a;
  auto rest = [&](size_t j) {
    for (; j < x.size(); j++) y.push_back(x[j]);
  };
  if (at(x, i) == 0 && at(x, i + 1) == 0) {
    int B = 15 * a + at(x, i + 2) + 6, q = B / 12, s = B % 12;
    size_t j = i + 3;
    int c = count(x, j, 6);
    if (c >= 2 && q >= 1 && c + q >= NEED[s] && at(x, j + c) == 0 && at(x, j + c + 1) == 0) {
      y = JUNK[s];
      y.insert(y.end(), c + q - LOSE[s], 6);
      y.push_back(0), y.push_back(0), y.push_back(5 * q + GAIN[s] + at(x, j + c + 2));
      rest(j + c + 3);
      return 1;
    }
    if (at(x, j) == 6 && at(x, j + 1) == 10) {
      c = count(x, j + 2, 6);
      size_t e = j + 2 + c;
      if (c >= 4 && q >= 1 && q + 2 >= NEED[s] && at(x, e) == 0 && at(x, e + 1) == 0) {
        y = JUNK[s];
        y.insert(y.end(), q + 2 - LOSE[s], 6);
        y.push_back(0), y.push_back(0), y.push_back(5 * q + GAIN[s] - 5);
        y.insert(y.end(), c - 2, 6);
        y.push_back(0), y.push_back(0), y.push_back(20 + at(x, e + 2));
        rest(e + 3);
        return 2;
      }
    }
    if (a >= 1) {
      y.insert(y.end(), a - 1, 6);
      y.push_back(0), y.push_back(0), y.push_back(at(x, i + 2) + 15);
      rest(i + 3);
      return 3;
    }
  }
  if (a >= 1 && at(x, i) == 4) {
    int two = at(x, i + 1) == 4;
    size_t j = i + 1 + two;
    int c = count(x, j, 6);
    if (c >= 3 && at(x, j + c) == 0 && at(x, j + c + 1) == 0) {
      int n = c / 3;
      y.insert(y.end(), a + 2 * n, 6);
      y.insert(y.end(), 1 + two, 4);
      y.insert(y.end(), c - 3 * n, 6);
      y.push_back(0), y.push_back(0), y.push_back(at(x, j + c + 2) + 15 * n);
      rest(j + c + 3);
      return 4;
    }
  }
  if (a >= 1 && at(x, i) == 4) {
    // the end of a build phase: w^a sep 0 0 1^N 0, then words or a barrier
    size_t j = i;
    Words sep;
    while (j < x.size() && x[j] && sep.size() < 5) sep.push_back(x[j++]);
    if (j + 3 >= x.size() || x[j] || x[j + 1]) return 0;
    int N = x[j + 2], u = N / 6 - 1, r = N % 6;
    size_t e = j + 3;
    bool bar = at(x, e) == 6 && at(x, e + 1) == 10;
    if (bar) e += 2;
    int c = count(x, e, 6);
    e += c;
    if (u < 0 || c < (bar ? 4 : 2) || at(x, e) || at(x, e + 1) || e >= x.size()) return 0;
    for (const End& t : ENDS) {
      if (t.sep != sep || t.r != r) continue;
      int p = (u + t.cut) % 2, m = (u + t.cut) / 2;
      const Last& l = t.last[p];
      int n = (bar ? 1 : c - 1) + m - l.need, k = a - t.a;
      if (n < 0 || k < 0) return 0;
      y.assign(k + l.a, 6);
      y.insert(y.end(), l.J.begin(), l.J.end());
      y.insert(y.end(), n + l.out, 6);
      y.push_back(0), y.push_back(0);
      if (bar) {
        y.push_back(l.be + 5 * m);
        y.insert(y.end(), c - 2, 6);
        y.push_back(0), y.push_back(0), y.push_back(20 + at(x, e + 2));
      } else {
        y.push_back(l.be + 5 * m + 5 + at(x, e + 2));
      }
      rest(e + 3);
      return 5;
    }
    for (const Direct& t : DIRECT) {
      if (t.sep != sep || t.r != r || bar || a < t.a) continue;
      y.assign(a - t.a + t.b, 6);
      y.insert(y.end(), t.J.begin(), t.J.end());
      y.insert(y.end(), u + t.cut, 5);
      y.insert(y.end(), c - 1, 6);
      y.push_back(0), y.push_back(0), y.push_back(5 + at(x, e + 2));
      rest(e + 3);
      return 5;
    }
  }
  return 0;
}

static void trim(Words& x) {
  while (!x.empty() && x.back() == 0) x.pop_back();
}

int main(int argc, char** argv) {
  ll N = atoll(argv[1]);
  int list = argc > 2 ? atoi(argv[2]) : 0;
  const ll M = 1 << 22;
  vector<signed char> t(2 * M, 0);
  ll p = M, lo = M, hi = M, last = 0, n = 0, covered[6] = {0}, uses[6] = {0}, bare = 0, nbare = 0, missed = 0;
  int q = 0, pending = -1;
  Words want;
  map<string, pair<ll, ll>> shapes;  // front of a tape without a rule: times, steps
  string cur;
  while (n < N) {
    int b = t[p];
    if (WR[q][b] < 0) {
      printf("halt at %lld\n", n);
      return 0;
    }
    t[p] = WR[q][b];
    p += MV[q][b];
    q = NX[q][b];
    n++;
    if (p < lo) lo = p;
    if (p > hi) hi = p;
    if (q || p > lo + 200 || t[p] || !t[p + 1] || t[p + 2] || t[p + 3] || !t[p + 4]) continue;
    bool clean = true;
    for (ll i = lo; i < p && clean; i++) clean = !t[i];
    if (!clean) continue;
    lo = p;
    static const char* P = "0100111111011110111110";
    for (int i = 0; P[i] && clean; i++) clean = t[p + i] == P[i] - '0';
    if (!clean) continue;
    Words x;
    int run = 0;
    for (ll i = p + 22; i <= hi + 1; i++) {
      if (t[i])
        run++;
      else
        x.push_back(run), run = 0;
    }
    trim(x);
    if (pending > 0) {
      if (x != want) {
        if (++missed > 100000) {
          printf("prediction not met\n");
          return 1;
        }
        continue;
      }
      covered[pending] += n - last, uses[pending]++;
    } else if (pending == 0) {
      bare += n - last, nbare++;
      auto& e = shapes[cur];
      e.first++, e.second += n - last;
    }
    last = n;
    pending = rule(x, want);
    trim(want);
    if (!pending) {
      cur = "";
      size_t i = 0;
      for (int g = 0; g < 7 && i < x.size(); g++) {
        int k = count(x, i, x[i]);
        cur += (x[i] > 40 ? "N" : to_string(x[i])) + (k > 2 ? "^n" : k == 2 ? "^2" : "") + " ";
        i += k;
      }
    }
  }
  static const char* NAME[6] = {"", "rebuild", "rebuild at a barrier", "drain", "build", "end of a build"};
  double all = last;
  for (int r = 1; r < 6; r++)
    printf("%-22s %8lld uses  %6.2f%% of the steps\n", NAME[r], uses[r], 100 * covered[r] / all);
  printf("%-22s %8lld parts %6.2f%% of the steps\n", "no rule", nbare, 100 * bare / all);
  vector<pair<ll, string>> o;
  for (auto& e : shapes) o.push_back({e.second.second, to_string(e.second.first) + " x  " + e.first});
  sort(o.rbegin(), o.rend());
  printf("%zu kinds of front without a rule\n", o.size());
  for (int i = 0; i < list && i < (int)o.size(); i++) printf("%14lld steps  %s\n", o[i].first, o[i].second.c_str());
}
