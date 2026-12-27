// D rounds at once: can a start word break down in round D (counted from 0) and not before?
//
// The word is read once, from the head outwards, and all D + 1 rounds are followed together.  For each round the state is
//   x, n    the D-units and C-calls that the next token receives,
//   need    whether the next token has to answer B (the modes come from the far end, so they are guessed and then checked),
//   cells   the cells written for the next round's word that are not yet a whole token.
// This state decides everything that can still happen, so start words of any length are covered by finitely many states
// as long as the counts stay below a limit.  The rules are formulas() of py/roundmap.py.
//
//   cascade all D NLAST NOTHER XLAST XOTHER STATES     every start word whose n and x stay below the limits in the
//                                                      last round and in the others; complete unless it says FULL
//   cascade beam D WIDTH LENGTH SEED                   word length by word length, keeping WIDTH states
//   cascade digits D M,M,... STATES                    a finite over-approximation: in round i a number >= M_i (a power
//                                                      of 2, at most 128) is known only modulo M_i.  "no breakdown"
//                                                      without FULL would prove that none exists
//
// `all` and `beam` print start words; each one is replayed round by round before it is printed.
//   g++ -O3 -std=c++20 -o cascade cascade.cpp
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef uint32_t u32;
typedef uint16_t u16;
enum { V, K, Q };
static const char *NAME = "VKQ";
static const int MAXR = 6, EXACT = 1 << 16;

static int R;                                     // rounds followed, D + 1
static u32 M[MAXR], NCAP[MAXR], XCAP[MAXR];
static bool broke;                                // the last round met a token that needs a C-call and has none

struct Level { u16 x, n; uint8_t need, cells; };
struct State {
  Level l[MAXR];
  int16_t h;                                      // height of the start word; -1 after its end
  bool operator==(const State &o) const { return !memcmp(this, &o, sizeof o); }
};

// ---- numbers: exact below M, else M + (value mod M) -----------------------------------------------------------------
static u32 shown(u32 m, u32 v, bool big) { return big || v >= m ? m + (v & (m - 1)) : v; }
static int halve(u32 m, u32 v, u32 *out) {
  if (v < m) { out[0] = v >> 1; return 1; }
  u32 low = (v - m) >> 1;
  out[0] = m / 2 + low;                           // the value was m + low digits
  out[1] = m + low;                               // or 2m and more
  out[2] = m + low + m / 2;
  return 3;
}
static int halve_up(u32 m, u32 v, u32 *out) {     // (v + 1) / 2
  if (v < m) { out[0] = shown(m, (v + 1) >> 1, false); return 1; }
  u32 up = (v - m + 1) >> 1;
  out[0] = shown(m, m / 2 + up, false);
  out[1] = m + (up & (m - 1));
  out[2] = m + ((up + m / 2) & (m - 1));
  return 3;
}

// ---- one token into round i; every possible result goes to `then` ---------------------------------------------------
struct Then {
  void *obj; void (*call)(void *, State &);
  template <class F> Then(F &f) : obj(&f), call([](void *p, State &s) { (*(F *)p)(s); }) {}
  void operator()(State &s) const { call(obj, s); }
};
static void feed(const State &s, int i, int token, const Then &then) {
  State q0 = s;
  if (i == R) { then(q0); return; }
  const Level in = s.l[i];
  const u32 m = M[i], x = in.x, n = in.n;
  const bool big = n >= m;
  u32 xs[3], ns[3];
  int nx = 1, kind = token;
  if (token == V) xs[0] = shown(m, 2 * x + 1, x >= m);
  else if (token == K) { kind = x & 1 ? Q : K; nx = halve(m, x, xs); }
  else { kind = x & 1 ? K : Q; nx = halve_up(m, x, xs); }
  if (xs[0] >= XCAP[i]) return;
  if (kind != Q && in.need) return;               // only a Q-like token can answer B
  for (int left = 0; left < 2; left++) {          // does the left neighbour answer B?
    if (kind == Q && left == in.need) continue;
    int c, bits = 2, nn = 1;
    if (!n && (kind == V || left)) { broke |= i == R - 1; continue; }
    if (kind == V && !left) { c = 0b0110; bits = 4; ns[0] = shown(m, 2 * n, big); }
    else if (kind == V) {
      c = n & 1 ? 0b0001 : 0b0101; bits = 4;
      ns[0] = n & 1 ? n : shown(m, big ? n + m - 1 : n - 1, big);
      if (n == m) ns[nn++] = m - 1;               // the value may be exactly m
    }
    else if (left) { c = 0b01; u32 d = kind == K ? 2 : 1; ns[0] = shown(m, big ? 2 * n + m - d : 2 * n - d, big); }
    else if (kind == K) { c = n & 1; nn = halve(m, n, ns); }
    else { c = 0b10; ns[0] = n; }
    if (ns[0] >= NCAP[i]) continue;
    int cells = in.cells, tokens[4], nt = 0;      // `cells` has a leading 1
    if (i < R - 1) {
      bool bad = false;
      for (int b = bits - 1; b >= 0 && !bad; b--) {
        cells = 2 * cells + (c >> b & 1);
        if (cells == 0b100) tokens[nt++] = K, cells = 1;
        else if (cells == 0b110) tokens[nt++] = Q, cells = 1;
        else if (cells == 0b11100) tokens[nt++] = V, cells = 1;
        else bad = cells == 0b101 || cells > 0b1111;
      }
      if (bad) continue;
    }
    for (int a = 0; a < nx; a++)
      for (int b = 0; b < nn; b++) {
        State q = s;
        q.l[i] = {(u16)xs[a], (u16)ns[b], (uint8_t)left, (uint8_t)cells};
        auto pass = [&](auto &self, State &z, int j) -> void {
          if (j == nt) { then(z); return; }
          auto next = [&](State &y) { self(self, y, j + 1); };
          feed(z, i + 1, tokens[j], next);
        };
        pass(pass, q, 0);
      }
  }
}

// The deficit never decreases, so m n <= 2^E, and E is the height of the next round's word plus 1 (cells 110 pending),
// plus 2 (1 pending, next token answers B) or minus 1 (otherwise); and x + 1 >= 2^height there.
static bool possible(const State &s) {
  for (int i = 0; i + 1 < R; i++) {
    int x = s.l[i + 1].x, n = min<int>(s.l[i].n, M[i]) * (1 + s.l[i].need);
    if (x >= (int)M[i + 1]) continue;
    int c = s.l[i].cells, d = c == 0b1110 ? 1 : c == 0b11 && s.l[i].need ? 2 : -1;
    if (d > 0 ? n > (x + 1) << d : 2 * n > x + 1) return false;
  }
  return true;
}

// ---- replay of a start word -----------------------------------------------------------------------------------------
static int breaks_at(string u) {                  // the round in which u breaks down, or R if none of the first R does
  typedef unsigned __int128 big;
  for (int r = 0; r < R; r++) {
    int h = 0;
    for (char c : u) h += c == 'V' ? 1 : -1;
    vector<int> kind;
    big x = 0, n = 2;
    for (size_t i = 0; i < u.size() + 4 * max(h, 0) + 200; i++) {
      char c = i < u.size() ? u[i] : 'K';
      if (x >> 120) return -1;
      kind.push_back(c == 'V' ? V : (c == 'K') == !(x & 1) ? K : Q);
      x = c == 'V' ? 2 * x + 1 : c == 'K' ? x / 2 : (x + 1) / 2;
    }
    vector<int> b(kind.size() + 1);
    for (size_t i = kind.size(); i-- > 0;) b[i] = kind[i] == Q && !b[i + 1];
    string cells = "110", next;
    for (size_t i = 0; i < kind.size(); i++) {
      if (n >> 120) return -1;
      bool odd = n & 1;
      if (kind[i] == V) {
        if (!n) return r;
        if (!b[i + 1]) cells += "0110", n *= 2;
        else cells += odd ? "0001" : "0101", n -= !odd;
      } else if (b[i + 1]) {
        if (!n && i < u.size()) return r;
        cells += n ? "01" : kind[i] == K ? "00" : "10";
        if (n) n = 2 * n - (kind[i] == K ? 2 : 1);
      } else if (kind[i] == K) cells += odd ? "01" : "00", n /= 2;
      else cells += "10";
    }
    if (n) return -1;
    while (cells.size() && cells.back() == '0') cells.pop_back();
    size_t end = cells.size();
    cells += "0000";
    for (size_t i = 0; i < end;) {
      if (cells.compare(i, 4, "1100") == 0) next += 'V', i += 4;
      else if (cells[i + 1] == '1') return r;
      else next += cells[i] == '1' ? 'Q' : 'K', i += 2;
    }
    u = next;
  }
  return R;
}
// w, or w with a short random suffix, if that breaks down in the last round
static string confirmed(const string &w) {
  static mt19937 g(1);
  for (int k = 0; k < 150; k++) {
    string z = w;
    for (int j = k ? 1 + g() % 8 : 0; j; j--) z += NAME[g() % 3];
    int h = 0, low = 0;
    for (char c : z) low = min(low, h += c == 'V' ? 1 : -1);
    if (low >= 0 && breaks_at(z) == R - 1) return z;
  }
  return "";
}

// ---- state tables ---------------------------------------------------------------------------------------------------
#pragma pack(push, 1)
struct Link { u32 from; char token; };
#pragma pack(pop)
struct Table {
  vector<State> s; vector<Link> link; vector<u32> slot;
  size_t limit; bool full = false;
  explicit Table(size_t n) : limit(n) { size_t k = 1; while (k < n + n / 2) k *= 2; slot.assign(k, 0); }
  void clear() { s.clear(); link.clear(); fill(slot.begin(), slot.end(), 0); }
  void add(const State &z, u32 from, int token) {
    u64 w[(sizeof(State) + 7) / 8] = {}, k = 0;
    memcpy(w, &z, sizeof z);
    for (u64 a : w) k = (k ^ a) * 0xff51afd7ed558ccdull, k ^= k >> 32;
    for (k &= slot.size() - 1; slot[k]; k = (k + 1) & (slot.size() - 1)) if (s[slot[k] - 1] == z) return;
    if (s.size() >= limit) { full = true; return; }
    s.push_back(z); link.push_back({from, (char)token}); slot[k] = s.size();
  }
};
static State first() {
  State s;
  memset(&s, 0, sizeof s);
  for (int i = 0; i < min(R, MAXR); i++) s.l[i] = {0, 2, 0, (uint8_t)(i < R - 1 ? 0b1110 : 1)};
  return s;
}
// Start words never go below height 0; after the end only Ks follow.  Returns false if the token cannot come here.
static bool start_token(State &s, int t) {
  if (s.h < 0) return t == K;
  if (t == V) { s.h++; return true; }
  if (s.h == 0 && t == Q) return false;
  s.h--;
  return true;
}

static void all(size_t limit, bool digits) {
  Table T(limit);
  T.s.reserve(limit); T.link.reserve(limit);
  T.add(first(), 0, 0);
  auto word = [&](u32 i) { string w; for (; i; i = T.link[i].from) w += NAME[(int)T.link[i].token]; reverse(w.begin(), w.end()); return w; };
  // in `digits`, first the states with the smallest counts, so that a false alarm shows early
  vector<vector<u32>> todo(256);
  vector<size_t> done(256);
  size_t i = 0, queued = 0, expanded = 0;
  int cur = 0;
  string hit;
  for (; expanded < T.s.size() && !T.full && hit.empty(); expanded++) {
    if (digits) {
      for (; queued < T.s.size(); queued++) {
        double q = 0;
        for (int j = 0; j < R; j++) q += (j == R - 1 ? 2 : .3) * log2(max<int>(1, T.s[queued].l[j].n));
        int b = min(255, (int)(8 * q));
        todo[b].push_back(queued);
        cur = min(cur, b);
      }
      while (done[cur] == todo[cur].size()) cur++;
      i = todo[cur][done[cur]++];
    } else i = expanded;
    for (int t = 0; t < 3 && hit.empty(); t++) {
      State s = T.s[i];
      if (!start_token(s, t)) continue;
      if (digits && s.h > 4) s.h = 4;             // 4 means 4 or more
      for (int again = 0; again < 1 + (digits && t != V && T.s[i].h == 4); again++) {
        if (again) s.h = 4;
        broke = false;
        auto add = [&](State &z) { if (z.l[R - 1].n && (R < 2 || z.l[R - 2].n) && (!digits || possible(z))) T.add(z, i, t); };
        feed(s, 0, t, add);
        if (broke) hit = digits ? word(i) + NAME[t] : confirmed(word(i) + NAME[t]);
      }
    }
  }
  map<int, pair<long, int>> last;                 // n in the last round -> states, largest x
  for (auto &s : T.s) if (s.l[R - 1].x >= 8) { auto &p = last[s.l[R - 1].n]; p.first++; p.second = max<int>(p.second, s.l[R - 1].x); }
  printf("%zu states%s, %s%s\n", T.s.size(), T.full ? " (FULL, not complete)" : "", hit.empty() ? "no breakdown" : "breakdown: ", hit.c_str());
  printf("smallest n in the last round where x >= 8:");
  int k = 0;
  for (auto &[n, p] : last) if (k++ < 5) printf("  %d (%ld states, x up to %d)", n, p.first, p.second);
  puts("");
}

static void beam(size_t width, int length, int seed) {
  mt19937_64 g(seed);
  Table T(width * 9 / 2);
  vector<State> cur{first()};
  vector<vector<Link>> past{{{0, 0}}};
  auto word = [&](int len, u32 i) { string w; for (; len; len--) { w += NAME[(int)past[len][i].token]; i = past[len][i].from; } reverse(w.begin(), w.end()); return w; };
  double best = 0;
  int smallest = 1 << 30;
  for (int len = 0; len < length; len++) {
    T.clear();
    for (u32 i = 0; i < cur.size(); i++)
      for (int t = 0; t < 3; t++) {
        State s = cur[i];
        if (!start_token(s, t)) continue;
        broke = false;
        auto add = [&](State &z) { if (z.l[R - 1].n && (R < 2 || z.l[R - 2].n)) T.add(z, i, t); };
        feed(s, 0, t, add);
        if (!broke) continue;
        string w = confirmed(word(len, i) + NAME[t]);
        if (w.size()) { printf("breaks down in round %d, %zu tokens: %s\n", R - 1, w.size(), w.c_str()); return; }
      }
    // keep the states with a small n^2 / (x + 1) in the last round and small x in all, the same number for every size of n
    vector<vector<pair<float, u32>>> group(17);
    for (u32 i = 0; i < T.s.size(); i++) {
      const Level &z = T.s[i].l[R - 1];
      double n = log2(z.n);
      if (z.x >= 8) smallest = min<int>(smallest, z.n);
      best = max(best, z.x / (double)z.n);
      double score = 2 * n - log2(z.x + 1.) + .3 * (g() >> 11) * 0x1p-53;
      for (int j = 0; j < R; j++) score += .2 * log2(T.s[i].l[j].x + 1.);
      group[(int)n].push_back({(float)score, i});
    }
    sort(group.begin(), group.end(), [](auto &a, auto &b) { return a.size() < b.size(); });
    vector<State> keep;
    vector<Link> link;
    for (size_t k = 0, room = width; k < group.size(); k++) {
      auto &b = group[k];
      size_t m = min(b.size(), room / (group.size() - k));
      if (m) nth_element(b.begin(), b.begin() + (m - 1), b.end());
      for (size_t j = 0; j < m; j++) { keep.push_back(T.s[b[j].second]); link.push_back(T.link[b[j].second]); }
      room -= m;
    }
    cur.swap(keep);
    past.push_back(link);
  }
  printf("no breakdown; smallest n in the last round where x >= 8: %d, largest x / n: %.1f\n", smallest, best);
}

int main(int c, char **v) {
  string cmd = c > 1 ? v[1] : "";
  auto num = [&](int i) { return (size_t)atof(v[i]); };
  if (c > 2) R = atoi(v[2]) + 1;
  for (int i = 0; i < MAXR; i++) M[i] = EXACT, NCAP[i] = XCAP[i] = EXACT;
  if (c < 5 || R < 1 || R > MAXR) puts("cascade all D NLAST NOTHER XLAST XOTHER STATES | beam D WIDTH LENGTH SEED | digits D M,M,... STATES");
  else if (cmd == "all" && c == 8) {
    for (int i = 0; i < R; i++) NCAP[i] = num(i == R - 1 ? 3 : 4), XCAP[i] = num(i == R - 1 ? 5 : 6);
    all(num(7), false);
  } else if (cmd == "beam" && c == 6) beam(num(3), atoi(v[4]), atoi(v[5]));
  else if (cmd == "digits") {
    stringstream in(v[3]);
    string a;
    for (int i = 0; i < R; i++) M[i] = getline(in, a, ',') ? stoi(a) : M[i - 1];
    all(num(4), true);
  }
}
