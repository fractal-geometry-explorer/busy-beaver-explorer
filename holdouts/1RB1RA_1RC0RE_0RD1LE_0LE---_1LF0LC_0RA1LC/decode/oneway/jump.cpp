// Exact accelerated run of the trip map of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC on run lists.
//
// The word is kept as tokens: single entries, runs (1 3)^m, and the blank right end. A trip reads the word from left to right and
// never looks back, so the word can be cut anywhere: a part of the word turns a sequence of arrivals into a new part and
// a sequence of departures. `feed` sends n equal arrivals into the word. It takes the part up to the first long run, finds a
// cycle of arrivals after which that part has the same shape with run lengths changed by constants, checks the cycle a second time, jumps
// over as many cycles as the shrinking runs allow, and sends the departures into the rest of the word in the same way.
//
//   g++ -O2 -std=c++17 -o jump jump.cpp
//   ./jump run T            blank-tape run up to trip T; prints the special trips: crossing 1 0, making 6 2 or 2 2
//   ./jump from T c DIGITS   the same from another start word (blank to its right), with its special trips
//   ./jump births T N       every birth (a trip that starts with c = 5), with the first N tokens of the word
//   ./jump lists T N       the same from given words, one per line on stdin, written like 5[20]14[7]11[30]14
//   ./jump arrive         lines `n word` on stdin: n arrivals after a 1 into a word that starts inside a run, 3[499]11[300]141; prints word and departures
//   ./jump meet T           lists fronts in phase 3 that are three copies behind the next one, up to trip T (meetings of fronts)
//   ./jump word T           prints the word after T trips (run-length form)
//   ./jump check T          compares with a plain simulation at many trips up to T
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
typedef long long ll;
struct Tok { short v; ll m; };          // v >= 0: the entry v (m = 1); v = -1: (1 3)^m; v = -2: blank, for ever
typedef std::vector<Tok> Word;          // back() is the leftmost token
struct St { char k; short p, x; bool operator==(const St &o) const { return k == o.k && p == o.p && x == o.x; } };
// k: I at the left end, W a 1 was just read, S run entry x built, Z / z one / two zeros read, K stopped
static const int LONG = 8, KEEP = 4, SHORT = 3, MANY = 48, MAXPER = 8;

static bool halted = false;
static int births = 0;
static std::string show(const Word &w, size_t most = 1000000);
static ll n10 = 0, n22 = 0, n62 = 0, literal = 0, jumps = 0, passes = 0, now_trip = 0, base = 0;
static std::vector<std::pair<ll, std::string>> events;
static bool seen = false;   // set by `one` whenever a trip crosses 1 0 or makes 2 2 or 6 2; no jump is made over such a trip
static void ev(ll &n, bool count, const char *s) { seen = true; if (count) { n++; events.push_back({now_trip, s}); } }

// push on the right end of a list kept left to right, in normal form (every 1 3 becomes part of a run)
static void add(Word &o, Tok t) {
  if (t.v == -1 && t.m == 0) return;
  if (t.v == 3 && !o.empty() && o.back().v == 1) { o.pop_back(); t = {-1, 1}; }
  if (t.v == -1 && !o.empty() && o.back().v == -1) { o.back().m += t.m; return; }
  o.push_back(t);
}
static void lit(Word &o, int v) { add(o, {(short)v, 1}); }
static void block(Word &o, int x, int &p) {
  if (x == 1) { p += 3; return; }
  if (x % 2 == 0) { lit(o, 1 + p); for (int i = 1; i < x / 2; i++) lit(o, 1); }
  else { lit(o, 2 + p); for (int i = 0; i < (x - 3) / 2; i++) lit(o, 1); }
  p = 2;
}
static St read(St s, int a, Word &o) {
  int p = s.p, x = s.x;
  switch (s.k) {
    case 'I': return {'S', 0, (short)a};
    case 'W': return {'S', s.p, (short)(a + 1)};
    case 'S':
      if (a == 1) { block(o, x, p); return {'W', (short)p, 0}; }
      if (a >= 2) { block(o, x, p); lit(o, 1 + p); lit(o, a - 2); return {'K', 0, 0}; }
      return {'Z', s.p, s.x};
    case 'Z':
      if (a >= 1) { block(o, x + 3, p); lit(o, a); return {'K', 0, 0}; }
      return {'z', s.p, s.x};
    case 'z':
      if (a >= 1) { halted = true; return {'K', 0, 0}; }
      block(o, x + 1, p); lit(o, 1 + p); return {'K', 0, 0};
  }
  return s;
}
// put a left-to-right list in front of a word
static void prepend(Word &w, const Word &o) {
  for (size_t i = o.size(); i-- > 0;) {
    Tok t = o[i];
    if (t.v == 1 && !w.empty() && w.back().v == 3) { w.pop_back(); t = {-1, 1}; }
    if (t.v == -1 && !w.empty() && w.back().v == -1) w.back().m += t.m; else w.push_back(t);
  }
}
// one arrival; returns the departure state, or K
static St one(Word &w, St s, bool count) {
  static Word o; o.clear();
  while (!w.empty() && s.k != 'K') {
    Tok t = w.back();
    if (t.v == -2) {
      if (s.k == 'I') { fprintf(stderr, "word empty\n"); exit(1); }
      s = read(s, 0, o); if (s.k == 'K') break; else continue;
    }
    w.pop_back();
    if (s.k == 'S' && s.x == 1 && s.p >= 2) ev(n10, count, "crosses 1 0");
    if (t.v >= 0) {
      s = read(s, t.v, o); continue;
    }
    while (t.m > 0 && s.k != 'K') {
      static Word e; e.clear();
      St s0 = s; Word &oo = o; size_t sz = oo.size();
      // read one copy into a scratch list to see what it leaves
      St a = read(s, 1, e);
      if (a.k == 'K') { for (Tok &q : e) add(o, q); s = a; t.m--; if (t.m) w.push_back(t); w.push_back({3, 1}); t.m = 0; break; }
      a = read(a, 3, e); t.m--; (void)sz;
      if (a == s0 && t.m > 0 && e.size() == 1 && e[0].v == -1) { add(o, {-1, 1 + t.m}); t.m = 0; s = a; }
      else if (a == s0 && t.m > 0 && e.size() == 2 && e[0].v == 3 && e[1].v == 1) { lit(o, 3); add(o, {-1, t.m}); lit(o, 1); t.m = 0; s = a; }
      else { for (Tok &q : e) add(o, q); s = a; }
    }
    if (t.m > 0) w.push_back(t);
  }
  if (s.k == 'K' && !o.empty()) {   // a new 2 stands where the trip stopped, or an entry stands before an old 2
    int a = o.size() > 1 ? o[o.size() - 2].v : -1, b = o.back().v, c = w.empty() ? -1 : w.back().v;
    if ((a == 2 && b == 2) || (b == 2 && c == 2)) ev(n22, count, "makes 2 2");
    if ((a == 6 && b == 2) || (b == 6 && c == 2)) ev(n62, count, "makes 6 2");
  }
  prepend(w, o);
  return s;
}

typedef std::vector<std::pair<St, ll>> Out;
static void put(Out *op, St s, ll n) { if (!op) return; Out &o = *op; if (!o.empty() && o.back().first == s) o.back().second += n; else o.push_back({s, n}); }

static bool same(const Word &a, const Word &b) {
  if (a.size() != b.size()) return false;
  for (size_t i = 0; i < a.size(); i++) if (a[i].v != b[i].v) return false;
  return true;
}
static void feed(Word &w, St q, ll n, Out *out, int depth);

// Pass over the part of the word that equal arrivals cross without changing it, in one go. The part ends just after a 1, where the
// arrival is back in its first state; what it sends on is the same arrival again.
static bool pass(Word &w, St q, ll &n, Out *out, int depth) {
  if (q.k != 'W') return false;
  static Word o, c; o.clear(); c.clear();
  St s = q; size_t best = w.size(), eq = 0; bool big = false, any = false;
  auto equal = [&] {   // what was written so far is what was read so far
    if (o.size() != c.size()) return false;
    while (eq + 1 < c.size() && o[eq].v == c[eq].v && o[eq].m == c[eq].m) eq++;
    return eq + 1 == c.size() && o[eq].v == c[eq].v && o[eq].m == c[eq].m;
  };
  for (size_t i = w.size(); i-- > 0;) {
    Tok t = w[i]; if (t.v == -2) break;
    if (t.v >= 0) {
      s = read(s, t.v, o); add(c, t); if (s.k == 'K') break;
      if (t.v == 1 && s == q) { if (!equal()) break; if (big || w.size() - i >= MANY) { best = i; any = true; } }
      continue;
    }
    St a = read(s, 1, o); if (a.k == 'K') break;
    add(c, {1, 1});
    if (a == q) { if (!equal()) break; if (big || t.m >= LONG || w.size() - i >= MANY) { best = i; any = true; big = true; } }
    s = read(a, 3, o); if (s.k == 'K') break;
    add(c, {3, 1});
    if (t.m > 1) {
      St b = read(s, 1, o); if (b.k == 'K') break;
      St u = read(b, 3, o); if (!(u == s)) break;
      add(c, {-1, 1});
      if (t.m > 2) {   // the other copies of the run go the same way
        if (o.back().v == -1) o.back().m += t.m - 2;
        else if (o.back().v == 1 && o.size() > 1 && o[o.size() - 2].v == -1) o[o.size() - 2].m += t.m - 2;
        else break;
        add(c, {-1, t.m - 2});
      }
    }
  }
  halted = false;   // a halt met while only looking is found again by the single trip that follows
  if (!any) return false;
  Word P(w.begin() + best, w.end()), R; Tok t = P[0]; bool run = t.v == -1; ll keep = 0;
  if (run) { keep = std::min<ll>(KEEP, t.m); if (t.m > keep) P[0].m -= keep; else P.erase(P.begin()); R.push_back({3, 1}); if (keep > 1) R.push_back({-1, keep - 1}); }
  w.resize(best); prepend(w, R); passes++;
  ll k = n; n = 0; feed(w, q, k, out, depth + 1);
  if (halted) return true;
  if (run) prepend(w, Word{{1, 1}});
  Word L(P.rbegin(), P.rend()); prepend(w, L);
  return true;
}

// Try to jump: find a part of the word that ends inside a long run and changes periodically. n is lowered by the arrivals used.
static bool jump(Word &w, St q, ll &n, Out *out, int depth) {
  size_t lim = w.size() > 60 ? w.size() - 60 : 0; 
  for (size_t i = w.size(); i-- > lim;) {
    if (w[i].v == -2) return false;
    if (w[i].v != -1 || w[i].m < LONG) continue;
    for (int cut = 0; cut < 2; cut++) {   // cut before a 1 or before a 3
      Word P(w.begin() + i, w.end()), R; P[0].m -= KEEP;
      if (cut) { P.insert(P.begin(), Tok{1, 1}); R = {{3, 1}, {-1, KEEP - 1}}; } else R = {{-1, KEEP}};
      Word A = P; std::vector<St> o1, o2; int per = 0; bool dead = false; seen = false;
      for (int t = 1; t <= MAXPER && t <= n && !per; t++) {
        St s = one(A, q, false); if (halted) { halted = false; dead = true; break; }
        if (s.k != 'K') o1.push_back(s);
        if (same(A, P)) per = t;
      }
      if (dead || !per) continue;
      bool ok = true; ll c = n / per; Word B = A;
      for (int t = 0; t < per && ok; t++) { St s = one(B, q, false); if (halted) { halted = false; ok = false; } if (s.k != 'K') o2.push_back(s); }
      if (seen) return false;
      if (!ok || !same(B, A) || o1 != o2) continue;
      for (size_t j = 0; j < P.size(); j++) {
        ll d = A[j].m - P[j].m; if (B[j].m - A[j].m != d) ok = false;
        if (d && P[j].v != -1) ok = false;
        if (d && P[j].m < SHORT) ok = false;
        if (d < 0) c = std::min(c, (P[j].m - SHORT - 4) / -d);
      }
      for (St &s : o1) if (!(s == o1[0])) ok = false;
      if (!ok) continue;
      if (c < 1) return false;
      jumps++;
      w.resize(i); prepend(w, R);
      if (!o1.empty()) feed(w, o1[0], c * (ll)o1.size(), out, depth + 1);
      if (halted) return true;
      for (size_t j = 0; j < P.size(); j++) P[j].m += c * (A[j].m - P[j].m);
      Word L(P.rbegin(), P.rend()); prepend(w, L);
      n -= c * per; return true;
    }
    return false;
  }
  return false;
}

static bool mt = false;
// logs "phase 3, gap 3, next front": token lists near the left end of w
static void meetlog(const Word &w, int depth) {
  size_t n = w.size();
  auto at = [&](size_t i) -> Tok { return i < n ? w[n - 1 - i] : Tok{-2, 0}; };
  for (size_t i = 0; i < 40 && i + 1 < n; i++) if (at(i).v == 3 && at(i + 1).v == -1 && at(i + 1).m == 3 && i > 0 && at(i - 1).v == -1) {
    size_t j = i + 2; std::string f; while (at(j).v >= 0) f += char('0' + at(j++).v);
    if (f != "14" && at(j).v == -1) printf("M %lld %d 3[3]%s right %lld\n", now_trip, depth, f.c_str(), at(j).m);
  }
}
static void feed(Word &w, St q, ll n, Out *out, int depth) {
  while (n > 0 && !halted) {
    if (w.empty()) { put(out, q, n); return; }
    if (depth == 0) now_trip = base - n;
    if (n >= 2 && pass(w, q, n, out, depth)) return;
    if (n >= 2 && jump(w, q, n, out, depth)) continue;
    if (halted) return;
    literal++;
    St s = one(w, q, true); if (halted) { printf("HALTS in about trip %lld\n", now_trip + 1); return; }
    if (s.k != 'K') put(out, s, 1);
    n--;
    if (mt) meetlog(w, depth);
    if (births && depth == 0 && !w.empty() && w.back().v == 5) printf("B %lld %s\n", base - n, show(w, births).c_str());
  }
}
static std::string show(const Word &w, size_t most) {
  std::string s; size_t c = 0;
  for (size_t i = w.size(); i-- > 0 && c < most; c++) {
    if (w[i].v == -2) break;
    if (w[i].v == -1) s += "[" + std::to_string(w[i].m) + "]"; else s += (w[i].v < 10 ? std::string(1, '0' + w[i].v) : "(" + std::to_string(w[i].v) + ")");
  }
  return s;
}
static Word start() { Word w; w.push_back({-2, 1}); Word o; lit(o, 2); lit(o, 1); lit(o, 3); prepend(w, o); return w; }
static void go(Word &w, ll n) { base += n; feed(w, {'I', 0, 0}, n, nullptr, 0); }

int main(int ac, char **av) {
  std::string m = ac > 1 ? av[1] : ""; ll T = ac > 2 ? atoll(av[2]) : 0; Word w = start();
  if (m == "from" && ac > 4) {   // from T c digits: any start word, blank to its right
    w.clear(); w.push_back({-2, 1}); Word o; lit(o, atoi(av[3])); for (char *q = av[4]; *q; q++) lit(o, *q - '0'); prepend(w, o);
    go(w, T); for (auto &e : events) printf("  trip %lld %s\n", e.first + 1, e.second.c_str()); if (!halted) printf("%s\n", show(w).c_str()); return 0;
  }
  if (m == "lists") {            // lists T N: reads words like 5[20]14[7]11[30]14 from stdin, prints the births of each up to trip T (at most the first N tokens)
    char buf[1 << 16];
    while (scanf("%65535s", buf) == 1) {
      w.clear(); w.push_back({-2, 1}); Word o;
      for (char *q = buf; *q; q++) if (*q == '[') { add(o, {-1, strtoll(q + 1, &q, 10)}); } else lit(o, *q - '0');
      prepend(w, o); base = 0; halted = false; births = ac > 3 ? atoi(av[3]) : 24; printf("> %s\n", buf); go(w, T);
    }
    return 0;
  }
  if (m == "arrive") {   // n arrivals into each word on stdin, prints word and departures
    char buf[1 << 16];
    while (scanf("%lld %65535s", &T, buf) == 2) {
      w.clear(); Word o;
      for (char *q = buf; *q; q++) if (*q == '[') { add(o, {-1, strtoll(q + 1, &q, 10)}); } else lit(o, *q - '0');
      prepend(w, o); base = T; halted = false; Out out; feed(w, {'W', 2, 0}, T, &out, 0);
      printf("%s ->", show(w).c_str()); for (auto &d : out) printf(" %c%d,%d x%lld", d.first.k, d.first.p, d.first.x, d.second); puts(halted ? " HALT" : "");
    }
    return 0;
  }
  if (m == "word") { go(w, T); printf("%s\n", show(w).c_str()); return 0; }
  if (m == "check") {   // plain simulation of the same map on single entries
    std::vector<int> v{2, 1, 3}; ll t = 0, next = 1; int good = 0;
    while (t < T && !halted) {
      Word o, r; r.push_back({-2, 1}); for (size_t i = v.size(); i-- > 0;) r.push_back({(short)v[i], 1});
      St s{'I', 0, 0}; o.clear(); std::vector<int> u;
      while (s.k != 'K') { int a = r.back().v == -2 ? 0 : r.back().v; if (r.back().v != -2) r.pop_back(); s = read(s, a, o); }
      for (Tok &q : o) { if (q.v == -1) for (ll k = 0; k < q.m; k++) { u.push_back(1); u.push_back(3); } else u.push_back(q.v); }
      for (size_t i = r.size(); i-- > 0;) if (r[i].v != -2) u.push_back(r[i].v);
      while (!u.empty() && !u.back()) u.pop_back();
      v.swap(u); t++;
      if (t == next) {
        Word x = start(); base = 0; go(x, t); std::vector<int> y;
        for (size_t i = x.size(); i-- > 0;) { if (x[i].v == -2) break; if (x[i].v == -1) for (ll k = 0; k < x[i].m; k++) { y.push_back(1); y.push_back(3); } else y.push_back(x[i].v); }
        while (!y.empty() && !y.back()) y.pop_back();
        if (y != v) { printf("DIFFERENT at trip %lld\n", t); return 1; }
        good++; next = t + 1 + t / 23;
      }
    }
    printf("same word as the plain simulation at %d trips up to %lld\n", good, t); return 0;
  }
  if (m == "meet") { mt = true; go(w, T); return 0; }
  if (m == "births") { births = ac > 3 ? atoi(av[3]) : 24; go(w, T); return 0; }
  if (m == "run") {
    go(w, T);
    printf("trips %lld: %lld jumps, %lld passes, %lld single trips, word has %zu tokens; crosses 1 0: %lld, 6 2: %lld, 2 2: %lld\n", T, jumps, passes, literal, w.size(), n10, n62, n22);
    for (auto &e : events) printf("  trip ~%lld %s\n", e.first, e.second.c_str());
    printf("%s\n", show(w, 60).c_str()); return 0;
  }
  puts("see the top of jump.cpp"); return 1;
}
