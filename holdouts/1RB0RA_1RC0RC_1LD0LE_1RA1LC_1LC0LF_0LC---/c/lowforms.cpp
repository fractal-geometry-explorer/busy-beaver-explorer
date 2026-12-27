// Every form the part of a round word below height H can take, whatever stands above height H.
//
//   lowforms list H N GAINS [LIMIT]   the closed list of forms; exit code 1 if one of them breaks down
//   lowforms next H N GAINS           reads forms, prints each with all its next forms ("!" marks a possible breakdown)
//
// Read a round word as a path (V up, K or Q down).  A form keeps the tokens below height H and writes one X for every
// maximal stretch of the path at height H or more; the first X stands for the leading Vs as well.  The word ends at height 0.
//
// In front of a token at height h let x + 1 = 2^h + e, x the number of D-units, and m n = 2^E (1 - d), n the number of C-calls,
// m = 2 if the token answers B and 1 otherwise, E = 1 + h + 3 (gains so far).  If nothing were lost or rounded, e and d would
// be 0.  An X may do anything within these bounds, anew in every round: raise e by 0 ... N, have any number of gains up to
// GAINS, and raise d by at most N 2^-(H + 1 + 3 (gains in front of it)).  Below height H the token rules are followed exactly.
// The forms start with all falls X (K|Q)^H.  If the list closes without a breakdown, then no word whose first H + 1 tokens are
// V, whose path stays at height H or more until its last fall, and whose stretches keep to these bounds in every round, ever
// breaks down.  That they do keep to them is NOT proved.
//
// The registers are kept as arithmetic progressions, so a large N costs little; sets are only ever enlarged.
//
// build: g++ -O3 -std=c++17 -pthread -o lowforms lowforms.cpp
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef long long ll;

static int H, N, GAINS;
static const int BITS = 60, FINE = 44;          // d is a multiple of 2^-BITS; heights above FINE are not resolved
static const ll ONE = 1LL << BITS;

struct Range {                                  // lo, lo + step, ..., hi
  ll lo, hi, step;
  bool operator==(const Range &o) const { return lo == o.lo && hi == o.hi && step == o.step; }
};
struct State {
  string out;                                   // the next form so far
  Range x, d;
  int gains;
  bool b, broken;                               // b: the token to come answers B (guessed one token ahead)
  bool operator==(const State &o) const {
    return x == o.x && d == o.d && gains == o.gains && b == o.b && broken == o.broken && out == o.out;
  }
};
struct Hash {
  size_t operator()(const State &s) const {
    uint64_t h = hash<string>()(s.out);
    for (ll v : {s.x.lo, s.x.hi, s.x.step, s.d.lo, s.d.hi, s.d.step, (ll)s.gains * 4 + s.b * 2 + s.broken}) {
      h = (h ^ (v + (h >> 29))) * 0x9E3779B97F4A7C15ULL;
      h ^= h >> 32;
    }
    return h;
  }
};
typedef unordered_set<State, Hash> States;

static ll unit(int e) { return e >= FINE ? 1 : e < 0 ? ONE : 1LL << (BITS - e); }     // 2^-e
static ll round_up(ll d, ll u) { return (d + u - 1) / u * u; }
static Range coarser(Range r, ll u) {           // rounded up to multiples of u
  r = {round_up(r.lo, u), round_up(r.hi, u), max(r.step, u)};
  if (r.lo == r.hi) r.step = u;
  return r;
}

static void put_x(string &out) { if (out.empty() || out.back() != 'X') out += 'X'; }
static void put(string &out, char token, int height) {
  if (height >= H && (token == 'V' || height > H)) put_x(out);
  else out += token;
}

// The two halves of a range: f(parity, half).
template <class F> static void by_parity(Range r, F f) {
  if (r.lo == r.hi) f(r.lo & 1, Range{r.lo, r.lo, 2});
  else if (!(r.step & 1)) f(r.lo & 1, r);
  else for (ll lo : {r.lo, r.lo + r.step}) if (lo <= r.hi) f(lo & 1, Range{lo, lo + (r.hi - lo) / (2 * r.step) * (2 * r.step), 2 * r.step});
}
// The same for the number of calls m n = (ONE - d) / u, given back as ranges of d.
template <class F> static void by_calls(Range d, ll u, F f) {
  if (d.step < u) d = coarser(d, u);
  by_parity(Range{(ONE - d.hi) / u, (ONE - d.lo) / u, max(1LL, d.step / u)},
            [&](int odd, Range n) { f(odd, Range{ONE - n.hi * u, ONE - n.lo * u, n.step * u}); });
}

static string closed_word(string s) {           // ends at height 0: the blank tape behind it reads K, K, K, ...
  int h = 0;
  for (char c : s) h = c == 'X' ? H : c == 'V' ? h + 1 : h - 1;
  while (h < 0 && s.back() == 'K') { s.pop_back(); h++; }
  if (h > 0) s.append(h, 'K');
  return s;
}

// All next forms of w.  Returns false if some round may break down.
static bool next_forms(const string &w, vector<string> &result) {
  bool good = true;
  States now, next;
  now.insert({"", {0, 0, 1}, {0, 0, 1}, 0, false, false});
  auto push = [&](State s) {
    if (s.x.lo == s.x.hi) s.x.step = 1;
    if (s.d.lo == s.d.hi) s.d.step = 1;
    if (s.broken) s.out.clear(), s.d = {0, 0, 1};
    s.gains = min(s.gains, 30);
    next.insert(move(s));
  };
  // no calls are left when d = 1: cut that value off; false if nothing else remains
  auto cut_empty = [](Range &d, bool &some_empty) {
    some_empty = d.hi >= ONE;
    if (!some_empty) return true;
    if (d.lo >= ONE) return false;
    d.hi = d.lo + (ONE - 1 - d.lo) / d.step * d.step;
    return true;
  };
  int h = 0;
  for (size_t i = 0;; i++) {
    next.clear();
    if (i >= w.size()) {                        // the blank tape: once x = 0 all tokens answer A and the calls are written in binary
      bool more = false;
      for (auto &s : now) {
        more |= s.x.hi > 0;
        if (s.x.lo > 0 || s.b) continue;
        if (s.broken) { good = false; continue; }
        int e = 1 + h + 3 * s.gains, top = min(e, H);
        ll u = unit(top);
        for (ll d = e > H ? round_up(s.d.lo, u) : s.d.lo;; d += e > H ? u : max(s.d.step, unit(e))) {
          bool last = d >= s.d.hi;
          string out = s.out;
          if (d < ONE) {
            if (e > H) put_x(out);
            int at = top;
            for (ll n = top > 0 ? (ONE - d) / u : 0; n; n /= 2) put(out, n & 1 ? 'Q' : 'K', at--);
          }
          result.push_back(closed_word(out));
          if (last) break;
        }
      }
      if (!more) break;
    }
    char c = i < w.size() ? w[i] : 'K';
    for (State s : now) {
      if (i >= w.size()) {
        if (s.x.hi == 0) continue;
        if (s.x.lo == 0) s.x.lo += s.x.step;
      }
      if (c == 'X') {
        if (s.b) continue;                      // an X begins with a V, and a V answers A
        for (int g = 0; g <= GAINS; g++) for (int b = 0; b < 2; b++) {      // if the token behind it answers B, its last token gains
          State r = s;
          put_x(r.out);
          r.b = b;
          r.gains = s.gains + g + b;
          r.x = i ? Range{s.x.lo, s.x.hi + N, 1} : Range{(1LL << H) - 1, (1LL << H) - 1 + N, 1};
          ll u = unit(1 + H + 3 * r.gains - b);
          r.d = {round_up(s.d.lo + (r.gains > 0), u), round_up(s.d.hi + max(1LL, N * unit(H + 1 + 3 * s.gains)), u), u};
          r.broken |= r.d.hi >= ONE;
          push(r);
        }
        continue;
      }
      int e = 1 + h + 3 * s.gains;
      ll u = unit(e);
      if (c == 'V') {
        for (int b = 0; b < 2 && !s.b; b++) {
          State r = s;
          r.b = b;
          r.x = {2 * s.x.lo + 1, 2 * s.x.hi + 1, 2 * s.x.step};
          bool empty = false, rest = r.broken || cut_empty(r.d, empty);
          if (empty) { State z = r; z.broken = true; push(z); }
          if (!rest) continue;
          if (r.broken || !b) { put(r.out, 'V', e); push(r); continue; }
          if (e > H) {                          // the new K or Q lies inside an X: its letter does not matter
            put_x(r.out);
            if (r.d.step < u) r.d = coarser(r.d, u);
            r.d.hi += u;
            r.d.step = u;
            push(r);
            continue;
          }
          by_calls(r.d, u, [&](int odd, Range d) {
            State z = r;
            z.d = odd ? d : Range{d.lo + u, d.hi + u, d.step};
            put(z.out, odd ? 'K' : 'Q', e);
            put(z.out, 'V', e - 1);
            push(z);
          });
        }
        continue;
      }
      by_parity(s.x, [&](int odd, Range x) {
        int up = c == 'Q';
        bool q_like = c == 'K' ? odd : !odd;
        for (int b = 0; b < 2; b++) {
          if ((q_like && !b) != s.b) continue;
          State r = s;
          r.b = b;
          r.x = {(x.lo + up) / 2, (x.hi + up) / 2, x.step / 2};
          if (r.broken) { push(r); continue; }
          if (!b && q_like) { push(r); continue; }
          bool empty, rest = cut_empty(r.d, empty);
          if (b) {                              // a gain
            if (empty) { State z = r; z.broken = true; push(z); }
            if (!rest) continue;
            put(r.out, 'V', e);
            r.gains++;
            ll loss = q_like ? unit(e + 1) : u;
            r.d = {min(ONE, r.d.lo + loss), min(ONE, r.d.hi + loss), r.d.step};
            push(r);
            continue;
          }
          if (empty) { State z = r; put(z.out, 'K', e); z.d = {ONE, ONE, 1}; push(z); }
          if (!rest) continue;
          if (e > H) { put_x(r.out); r.d = coarser(r.d, unit(e - 1)); push(r); continue; }
          by_calls(r.d, u, [&](int calls_odd, Range d) {
            State z = r;
            put(z.out, calls_odd ? 'Q' : 'K', e);
            z.d = e <= 1 ? Range{ONE, ONE, 1} : coarser(d, unit(e - 1));
            z.d.hi = min(z.d.hi, ONE);
            push(z);
          });
        }
      });
    }
    h = c == 'X' ? H : c == 'V' ? h + 1 : h - 1;
    now.swap(next);
  }
  sort(result.begin(), result.end());
  result.erase(unique(result.begin(), result.end()), result.end());
  return good;
}

static int list(size_t limit) {
  unordered_map<string, int> index;
  vector<string> forms;
  vector<int> from;
  auto add = [&](const string &w, int parent) {
    if (index.emplace(w, forms.size()).second) { forms.push_back(w); from.push_back(parent); }
  };
  for (int q = 0; q < 1 << H; q++) {
    string w = "X";
    for (int i = 0; i < H; i++) w += q >> i & 1 ? 'Q' : 'K';
    add(w, -1);
  }
  int workers = max(1u, thread::hardware_concurrency());
  for (size_t done = 0; done < forms.size();) {
    size_t end = min(forms.size(), done + 500);
    vector<vector<string>> found(end - done);
    vector<char> good(end - done);
    atomic<size_t> job{done};
    vector<thread> pool;
    for (int t = 0; t < workers; t++) pool.emplace_back([&] {
      for (size_t j; (j = job++) < end;) good[j - done] = next_forms(forms[j], found[j - done]);
    });
    for (auto &t : pool) t.join();
    for (size_t j = done; j < end; j++) {
      if (!good[j - done]) {
        printf("may break down: %s\n", forms[j].c_str());
        for (int p = from[j]; p >= 0; p = from[p]) printf("   comes from %s\n", forms[p].c_str());
        return 1;
      }
      for (auto &w : found[j - done]) add(w, j);
    }
    done = end;
    if (forms.size() > limit) { printf("more than %zu forms, %zu of them done\n", limit, done); return 2; }
  }
  size_t longest = 0, falls = 0;
  for (size_t j = 0; j < forms.size(); j++) {
    if (forms[j].size() > forms[longest].size()) longest = j;
    falls += forms[j].find('V') == string::npos;
  }
  printf("H = %d, N = %d, gains to %d: closed, %zu forms, none breaks down; %zu are a single fall; the longest is %s\n", H, N, GAINS,
         forms.size(), falls, forms[longest].c_str());
  return 0;
}

int main(int c, char **v) {
  if (c < 5) { puts("lowforms list H N GAINS [LIMIT] | lowforms next H N GAINS"); return 2; }
  H = atoi(v[2]);
  N = atoi(v[3]);
  GAINS = atoi(v[4]);
  if (!strcmp(v[1], "list")) return list(c > 5 ? atoll(v[5]) : 1000000);
  for (string w; cin >> w;) {
    vector<string> found;
    bool good = next_forms(w, found);
    printf("%s%s", w.c_str(), good ? "" : " !");
    for (auto &s : found) printf(" %s", s.c_str());
    puts("");
  }
}
