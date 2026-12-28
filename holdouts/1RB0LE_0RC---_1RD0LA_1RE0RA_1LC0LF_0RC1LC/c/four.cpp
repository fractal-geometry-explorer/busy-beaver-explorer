// What a halt of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC needs, and how close walls like the real one come to it.
// Walls are lists of blocks of 1s with single 0s between them, as in runs.cpp (included for its rule table).
// The WINDOW of a wall is the smallest distance, in blocks, from an irregular block to the third next one
// (99: fewer than four irregular blocks).  The CORE is  6|10  2 1 2 1  and then an irregular block: its window is 5.
//   g++ -O3 -o four four.cpp        (needs runs.cpp and bounce.c beside it)
//   ./four all N                    every wall of N blocks of length 1 5 2 6 10 3 4, one bounce
//   ./four random SEED WALLS        random walls of 7 to 18 blocks, one bounce
//   ./four squeeze SEED SECONDS     hill climb over walls with one marker: make the window small at a later bounce
//   ./four run SEED TRIALS BOUNCES GAP RIGHT LEFT
//        walls like the real one at bounce 4.4e11, with the long middle and right parts cut to about GAP and RIGHT
//        blocks whenever they get longer (LEFT: the same for the part before the first marker); no halt, and the
//        smallest windows seen
#define main runs_main
#include "runs.cpp"
#undef main
#include <algorithm>
#include <ctime>
#include <map>
#include <random>
mt19937_64 rng;
ll pick(ll a, ll b) { return a + (ll)(rng() % (b - a + 1)); }
bool odd(ll x) { return x < 0 || x >= MARK; }                       // irregular
// one bounce of the machine: 0 fine, 1 halt, 2 no answer
int bounceOf(const Vec &w, Vec &r) {
  const ll PAD = 4096;
  vector<uint8_t> t(PAD, 0);
  for (ll x : w) { t.insert(t.end(), x < 0 ? -x : x >= MARK ? 4 * (x - MARK) + 2 : 4 * x + 1, 1); t.push_back(0); }
  t.push_back(1); t.push_back(1);
  long pos = t.size(), out[3];
  t.resize(pos + 8, 0);
  int st = bounce(t.data(), t.size(), pos, 1L << 40, out);
  if (st) return st == 1 ? 1 : 2;
  ll a = 0, e = out[2];
  while (!t[a]) a++;
  while (!t[e - 1]) e--;
  r.clear();
  for (ll i = a; i < e;) { ll j = i; while (j < e && t[j]) j++; ll b = j - i; r.push_back(b % 4 == 1 ? b / 4 : b % 4 == 2 ? MARK + b / 4 : -b); i = j + 1; }
  r.pop_back();
  return 0;
}
// smallest window; the marker <0> that ends a wall after a flip is not counted
int window(const Vec &w, string *where = nullptr) {
  vector<int> p;
  for (size_t i = 0; i < w.size(); i++) if (odd(w[i])) p.push_back(i);
  int best = 99;
  for (size_t i = 3; i < p.size(); i++) if (p[i] - p[i - 3] < best) {
    best = p[i] - p[i - 3];
    if (where) *where = "from place " + to_string(p[i - 3]) + ": " + show(Vec(w.begin() + p[i - 3], w.begin() + min<size_t>(w.size(), p[i] + 4)));
  }
  return best;
}
bool core(const Vec &w) {
  for (size_t i = 0; i + 5 < w.size(); i++)
    if ((w[i] == MARK + 1 || w[i] == MARK + 2) && w[i + 1] == MARK && !w[i + 2] && w[i + 3] == MARK && !w[i + 4] && odd(w[i + 5])) return true;
  return false;
}
struct Halts {
  ll walls = 0, halts = 0, withCore = 0, coreWalls = 0; map<int, ll> kinds; map<int, pair<ll, ll>> byWindow;
  void one(const Vec &w) {
    Vec u; walls++;
    bool c = core(w); coreWalls += c;
    auto &b = byWindow[window(w)]; b.second++;
    if (bounceOf(w, u) != 1) return;
    b.first++;
    halts++; withCore += c;
    kinds[count_if(w.begin(), w.end(), odd)]++;
    if (!c && halts - withCore <= 5) printf("halt without the core: %s\n", show(w).c_str());
  }
  void report() {
    printf("%lld walls, %lld halts, %lld of them with the core (%lld walls have it); halts by number of irregular blocks:", (long long)walls, (long long)halts, (long long)withCore, (long long)coreWalls);
    for (auto &k : kinds) printf(" %d:%lld", k.first, (long long)k.second);
    printf("\nhalts / walls by window:");
    for (auto &k : byWindow) printf(" %d:%lld/%lld", k.first, (long long)k.second.first, (long long)k.second.second);
    puts("");
  }
};
void squeeze(double seconds) {
  auto more = [&] { return (double)clock() / CLOCKS_PER_SEC < seconds; };
  auto fits = [](const Vec &w) { int k = 0; for (size_t i = 0; i < w.size(); i++) if (odd(w[i])) { k++; if (i < 3 || i + 3 > w.size()) return false; } return k == 1 && w.size() <= 70; };
  ll walls = 0, bounces = 0, halts = 0; map<int, ll> ends; int record = 100; string at;
  auto tight = [&](Vec w, string &where) {
    Vec s = w; int best = 99; walls++;
    for (int n = 0; n < 900 && w.size() <= 500; n++) {
      Vec u; bounces++; int st = bounceOf(w, u);
      if (st == 1) { halts++; printf("HALT from %s\n", show(s).c_str()); return 0; }
      if (st) break;
      w = u; if (n >= 15) { string x; int k = window(w, &x); if (k < best) { best = k; where = x; } }
    }
    return best; };
  while (more()) {
    Vec w;
    do { w.clear(); for (int n = pick(12, 32); n--;) { w.push_back(0); w.push_back(pick(0, 3) ? 1 : pick(1, 3)); } w[pick(3, w.size() - 4)] = MARK + pick(0, 2); } while (!fits(w));
    string x; int best = tight(w, x);
    for (int stale = 0; stale < 60 && more();) {
      Vec t = w;
      for (int k = pick(1, 3); k--;) { int i = pick(0, t.size() - 1);
        switch (pick(0, 3)) { case 0: t[i] = odd(t[i]) ? MARK + pick(0, 3) : pick(0, 3); break; case 1: t.erase(t.begin() + i); break;
          case 2: t.insert(t.begin() + i, pick(0, 1)); break; default: if (i + 1 < (int)t.size()) swap(t[i], t[i + 1]); } }
      if (!fits(t)) { stale++; continue; }
      string y; int s = tight(t, y); stale = s < best ? 0 : stale + 1; if (s <= best) { best = s; w = t; x = y; }
    }
    ends[best]++; if (best < record) { record = best; at = x; }
  }
  printf("%lld walls with one marker, %lld bounces, %lld halts; smallest window after each climb:", (long long)walls, (long long)bounces, (long long)halts);
  for (auto &e : ends) printf(" %d(x%lld)", e.first, (long long)e.second);
  printf("\nsmallest %d, %s\n", record, at.c_str());
}
// remove an even number of blocks from every part between irregular blocks that is too long
bool shorten(Vec &w, int gap, int right, int left) {
  vector<int> p; for (size_t i = 0; i < w.size(); i++) if (odd(w[i])) p.push_back(i);
  if (!p.empty() && p.back() == (int)w.size() - 1) p.pop_back();
  if (p.empty()) return false;
  p.push_back(w.size());
  bool did = false; Vec o; int a = 0;
  for (size_t k = 0; k < p.size(); k++) {
    int b = p[k], n = b - a, most = k == 0 ? left : k + 1 == p.size() ? right : gap, keep = n, drop = 0;
    if (n > most) { drop = (n - most * 3 / 4) / 2 * 2; keep = min<int>(k ? most / 3 + 2 * pick(0, most / 6) : most * 2 / 3, n - drop); did = true; }
    o.insert(o.end(), w.begin() + a, w.begin() + a + keep);
    o.insert(o.end(), w.begin() + a + keep + drop, w.begin() + min<size_t>(w.size(), b + 1));
    a = b + 1;
  }
  w = o; return did;
}
void run(int trials, ll bounces, int gap, int right, int left) {
  ll total = 0, halts = 0, front = 0, bare = 0; map<int, ll> win, three, most; string at; int record = 99;
  for (int t = 0; t < trials; t++) {
    Vec w = {0, 1, 0, 1, 0, MARK, 0};
    auto value = [&] { ll z = pick(0, 99); return z < 45 ? 1 : z < 85 ? 2 : pick(3, 6); };
    for (int i = 0; i < gap / 2 - 1; i++) { w.push_back(value()); w.push_back(0); }
    w.push_back(MARK + 1);
    for (int i = 0; i < right / 2; i++) { w.push_back(0); w.push_back(i % 5 == 4 ? pick(2, 3) : 1); }
    Seq L, R; for (ll x : w) L.push(x);
    Vec head; size_t kinds = 0;
    for (ll n = 0; n < bounces; n++, total++) {
      Seq l0 = L, r0 = R; bool ok = true, vp = R.n % 2 == 0, br = scan(L, R, vp), look = false;
      if (br && R.empty() && L.back() == 0 && L.n >= 2 && L.back2() == 0) { L.pop(); L.pop(); L.push(1); }
      else if (br && R.empty() && L.back() == MARK && L.n >= 3 && L.back2() == 0) {
        L.pop(); L.pop(); ll c = L.back();
        if (!val(c)) ok = false; else { L.pop(); L.push(c + 1); ok = step(L, R) == LOCAL; giveBack(L, R, 0); L.put({0, 1, 0, 0}); }
      } else {
        ll keep = R.n; Kind k = step(L, R); ok = k != FAIL; look = k == PASS || k == FLIP;
        if (k == FLIP) L.push(MARK);
        else if (k == LOCAL) { if (R.n > keep) giveBack(L, R, keep % 2); R.pushBack({0, 2}); }
      }
      if (!ok) {                                                    // no rule in the table: ask the machine
        Vec s = words(l0, r0), u; bare++; look = true;
        if (int st = bounceOf(s, u)) { halts++; printf("%s in trial %d after %lld bounces: %s\n", st == 1 ? "HALT" : "NO ANSWER", t, (long long)n, show(s).c_str()); break; }
        L.clear(); R.clear(); for (ll x : u) L.push(x);
      }
      auto z = irregular(L, R);
      for (size_t i = 2; i < z.size(); i++) three[z[i].first - z[i - 2].first]++;
      if (z.size() >= 4) { bool near = false;
        for (size_t i = 3; i < z.size(); i++) { ll d = z[i].first - z[i - 3].first; win[d]++; near |= d < record; }
        if (near) record = min(record, window(words(L, R), &at)); }
      kinds = max(kinds, z.size());
      if (!look) continue;
      Vec s = words(L, R), h; if (z.size() >= 2) h.assign(s.begin(), s.begin() + z[0].first + 1);
      if (h != head) { front++; head = h; }
      if (shorten(s, gap, right, left)) { L.clear(); R.clear(); for (ll x : s) L.push(x); }
    }
    most[kinds]++;
  }
  printf("%d trials, %lld bounces (%lld without a rule, run on the machine), %lld changes before the first marker, %lld halts; most irregular blocks at once:", trials, (long long)total, (long long)bare, (long long)front, (long long)halts);
  for (auto &k : most) printf(" %d(x%lld)", k.first, (long long)k.second);
  printf("\nwindows (up to 20):"); for (auto &k : win) if (k.first <= 20) printf(" %d(x%lld)", k.first, (long long)k.second);
  printf("\nsmallest %d, %s\n", record, at.c_str());
  printf("distance to the second next irregular block (up to 5):"); for (auto &k : three) if (k.first <= 5) printf(" %d(x%lld)", k.first, (long long)k.second);
  puts("");
}
int main(int argc, char **argv) {
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "all" && argc == 3) {
    const ll A[] = {0, 1, MARK, MARK + 1, MARK + 2, -3, -4}; int n = atoi(argv[2]); ll total = 1; for (int i = 0; i < n; i++) total *= 7;
    Halts h; for (ll k = 0; k < total; k++) { Vec w; for (ll q = k, i = 0; i < n; i++, q /= 7) w.push_back(A[q % 7]); h.one(w); } h.report();
  } else if (mode == "random" && argc == 4) {
    rng.seed(atoi(argv[2])); Halts h;
    for (ll k = atof(argv[3]); k--;) { Vec w; int d = pick(1, 8);
      for (int n = pick(7, 24); n--;) w.push_back(pick(0, 9) >= d ? (pick(0, 1) ? 0 : pick(0, 5)) : pick(0, 1) ? MARK : pick(0, 2) ? MARK + pick(1, 5) : pick(0, 1) ? -(4 * pick(1, 4)) : -(4 * pick(1, 4) - 1));
      h.one(w); } h.report();
  } else if (mode == "squeeze" && argc == 4) { rng.seed(atoi(argv[2])); squeeze(atof(argv[3])); }
  else if (mode == "run" && argc == 8) { rng.seed(atoi(argv[2])); run(atoi(argv[3]), atof(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7])); }
  else { puts("see the top of four.cpp"); return 1; }
}
