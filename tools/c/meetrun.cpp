// Exact fast simulator for machines whose tape is a background 0101... with irregular spots, for any such machine.
//
//   g++ -O3 -march=native -std=c++17 -o meetrun meetrun.cpp
//   ./meetrun MACHINE run SIZE [CHECKPOINT] [SECONDS]  from blank tape, or from the checkpoint file, which is updated
//   ./meetrun MACHINE check STEPS                      the same, then compare the whole tape with a plain simulator
//   ./meetrun MACHINE tapes PT STEPS N SEED PER        N made-up tapes: the run at step PT with every gap above 40 cells
//                                                      changed at random by a multiple of PER (even), run STEPS more steps;
//                                                      halts within 10^9 steps are repeated on a plain simulator
//   ./meetrun MACHINE stages AC PT TENS N SEED PER SECONDS   for the machines of holdouts/halving-cascade: how often the
//                                                      three places before a halt are met, per tenfold of steps (N = 0: in the run)
//                                                      an argument more, log: each pair 00 1 00 made (B, the 80 cells left of it and 45 from there on,
//                                                      size, clusters and gaps to the left) and each place met (1, 2, 3)
//   ./meetrun MACHINE soup STEPS N SEED MODE G         N random tapes: 2 to 9 separators, gaps up to 2G cells, head at the
//                                                      left end in state E (MODE 0: all separators 00; 1: 00 and 11 mixed)
//
// Spots with two equal cells side by side that are fewer than SPLIT cells apart form a cluster. The tape is kept as a list of
// clusters (their cells) and gaps (numbers of alternating cells). The head crosses a gap in a fixed rhythm, found from the
// table (rhythms). What happens at a cluster (a meeting) depends only on its cells, the side and the state, as long as the
// head stays inside the alternating cells around it; so each meeting is run once, on single cells, and remembered. If a gap
// is too short for that, the cells of both clusters are run as one piece.
//
// Cycles are jumped: when the last P meetings repeat the P before them (same cluster, cells and state), the gaps change by
// the same amounts each time; if those are multiples of the periods of the rhythms and all gaps stay long enough for m more
// cycles, m cycles are done at once. SIZE is the number of steps in floating point; the exact step count is kept below 10^36.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 LL;
static int W[6][2], D[6][2], N[6][2];
static const int SPLIT = 20;
// The steady rhythms on the alternating background, to the right (d = 0) and to the left (d = 1), that write every cell
// changed (f = 1) or unchanged (f = 0): the largest closed sets of (state, symbol read).  way[d][s][r]: 0 none, 1 + f.
static int way[2][6][2];
static vector<int> trav[2][6][2];  // the states after 0, 1, 2, ... cells of travel, up to the period
static int per[2][6][2];
static int LCM = 1;                // of the periods of travel
static void rhythms() {
  for (int d = 0; d < 2; d++)
    for (int f = 0; f < 2; f++) {
      bool in[6][2];
      for (int s = 0; s < 6; s++)
        for (int r = 0; r < 2; r++) in[s][r] = N[s][r] >= 0 && D[s][r] == (d ? -1 : 1) && W[s][r] == (f ? 1 - r : r);
      for (bool ch = true; ch;) {
        ch = false;
        for (int s = 0; s < 6; s++)
          for (int r = 0; r < 2; r++)
            if (in[s][r] && !in[N[s][r]][1 - r]) in[s][r] = false, ch = true;
      }
      for (int s = 0; s < 6; s++)
        for (int r = 0; r < 2; r++)
          if (in[s][r]) way[d][s][r] = 1 + f;
    }
  for (int d = 0; d < 2; d++)
    for (int s = 0; s < 6; s++)
      for (int r = 0; r < 2; r++)
        if (way[d][s][r]) {
          map<pair<int, int>, int> seen;
          int a = s, b = r;
          vector<int>& v = trav[d][s][r];
          while (!seen.count({a, b})) {
            seen[{a, b}] = v.size();
            v.push_back(a);
            a = N[a][b], b = 1 - b;
          }
          per[d][s][r] = v.size() - seen[{a, b}];
          LCM = lcm(LCM, per[d][s][r]);
        }
}
static bool goR(int s, int r) { return way[0][s][r]; }
static bool goL(int s, int r) { return way[1][s][r]; }
static bool readMachine(const string& m) {
  if (m.size() != 41) return false;
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      const char* p = m.c_str() + 7 * s + 3 * r;
      if (p[2] == '-') { N[s][r] = -1; continue; }
      W[s][r] = p[0] - '0', D[s][r] = p[1] == 'R' ? 1 : -1, N[s][r] = p[2] - 'A';
    }
  rhythms();
  return true;
}
static string str(LL x) {
  if (x == 0) return "0";
  string r;
  for (; x > 0; x /= 10) r += char('0' + (int)(x % 10));
  reverse(r.begin(), r.end());
  return r;
}
static LL parse(const string& s) {
  LL x = 0;
  for (char c : s) x = x * 10 + (c - '0');
  return x;
}
static vector<string> word;
static size_t wordCells = 0;  // in all words together
static unordered_map<string, int> wid;
static int wordId(const string& s) {
  auto it = wid.find(s);
  if (it != wid.end()) return it->second;
  word.push_back(s);
  wordCells += s.size();
  return wid[s] = word.size() - 1;
}
enum { EXIT, HALT, EDGE };
// a piece of tape after the head has left it
struct Piece {
  int kind;           // EXIT, HALT or EDGE (the cells given around it were not enough: edge = side)
  int edge;
  int out;            // 0: leaves to the right, 1: to the left
  int st, rd;         // state and symbol read when it leaves
  int flip;           // the travel exchanges 0 and 1
  int from;           // cell where the steady travel starts
  int lo, hi;         // outermost cells whose value matters
  ll steps;
  int st3[3] = {0, 0, 0};  // times the watched places were met (watch)
  vector<int> w;      // clusters left behind
  vector<int> a, b;   // their first and last cells
  vector<string> log; // what logPairs prints
};
// Places to count, for the machines of holdouts/halving-cascade (MACHINE:ac, the two states a and c of the core): S1 = c> 0 1 0 0,
// S2 = a> 1 1 1 0 0, S3 = a> 1 0 0, each with a 1 somewhere further right.
static int watchA = -1, watchC = -1;
static bool logPairs = false;  // print the places, and where a pair 00 1 00 is made: a> 1 0 1 0 0 with a 1 further right
static int watched(const vector<char>& t, int p, int s, bool rb) {
  int n = t.size(), k = -1;
  if (p + 5 >= n) return -1;
  if (s == watchC && !t[p] && t[p + 1] && !t[p + 2] && !t[p + 3]) k = 0;
  if (s == watchA && t[p] && t[p + 1] && t[p + 2] && !t[p + 3] && !t[p + 4]) k = 1;
  if (s == watchA && t[p] && !t[p + 1] && !t[p + 2]) k = 2;
  if (k < 0 || !rb) return k;
  for (int x = p + (k == 0 ? 4 : k == 1 ? 5 : 3); x < n; x++) if (t[x]) return k;
  return -1;
}
static const ll LIMIT = 1LL << 32;
// cells t[0..], the piece proper is t[L..R]; the head is inside; lb/rb: blank tape on that side
static Piece runPiece(vector<char>& t, int L, int R, int p, int s, bool lb, bool rb) {
  Piece q;
  int n = t.size(), lo = L, hi = R;
  ll k = 0;
  while (true) {
    if (p < lo) {
      if (!lb && p >= 1 && goL(s, t[p])) { q.out = 1; break; }
      lo = p;
    }
    if (p > hi) {
      if (!rb && p <= n - 2 && goR(s, t[p])) { q.out = 0; break; }
      hi = p;
    }
    if (p < 2 || p > n - 3) { q.kind = EDGE; q.edge = p >= 2; return q; }
    int c = (unsigned char)t[p];
    if (N[s][c] < 0) { q.kind = HALT; q.steps = k; q.from = p; return q; }
    if (watchA >= 0) { int z = watched(t, p, s, rb); if (z >= 0) q.st3[z]++;
      if (logPairs) {
        if (z >= 0) q.log.push_back(string(1, '1' + z));
        if (s == watchA && p > 80 && p + 7 < n && t[p] && !t[p + 1] && t[p + 2] && !t[p + 3] && !t[p + 4]) {
          bool one = !rb;
          for (int x = p + 5; x < n && !one; x++) one = t[x];
          string e = "B ";
          for (int x = p - 80; x < p + 45 && x < n; x++) e += char('0' + t[x]);
          if (one) q.log.push_back(e);
        }
      }
    }
    t[p] = W[s][c];
    p += D[s][c];
    s = N[s][c];
    if (++k > LIMIT) { puts("a meeting without end?"); exit(3); }
  }
  q.kind = EXIT; q.steps = k; q.st = s; q.rd = t[p]; q.from = p;
  q.flip = way[q.out][s][t[p]] - 1;
  q.lo = min(lo, q.out ? p : lo) - 1;
  q.hi = max(hi, q.out ? hi : p) + 1;
  if (q.flip) {
    if (q.out == 0) for (int i = p; i < n; i++) t[i] ^= 1;
    else for (int i = p; i >= 0; i--) t[i] ^= 1;
  }
  int f = 0, l = n - 1;
  while (f < n && !t[f]) f++;
  while (l >= 0 && !t[l]) l--;
  for (int i = 0; i + 1 < n; i++)
    if (t[i] == t[i + 1]) {
      if (q.b.size() && i - q.b.back() - 1 < SPLIT) q.b.back() = i + 1;
      else q.a.push_back(i), q.b.push_back(i + 1);
    }
  if (lb) q.a[0] = min(f, q.b[0]);
  if (rb) q.b.back() = max(l, q.a.back());
  for (size_t j = 0; j < q.a.size(); j++) {
    string z;
    for (int i = q.a[j]; i <= q.b[j]; i++) z += char('0' + t[i]);
    q.w.push_back(wordId(z));
  }
  return q;
}
struct Tape {
  vector<int> cl;
  vector<LL> gap;  // gap[i] is left of cluster i; gap[0] and the last one are unused
  int i = 0, side = 0, s = 0, flip = 1;  // the head has just come to cluster i: on its first cell (side 0) or its last (side 1)
  ll seen[3] = {0, 0, 0};  // watched places
  LL steps = 0;       // exact below 10^36; after that only size counts
  long double size = 0;
  LL since = 0;       // steps since the meetings in hist began
  ll meetings = 0, joins = 0, jumps = 0;
};
static vector<int> memo;  // by word, side, state and blank ends; -1: not run yet
static vector<Piece> pieces;
static const int CTX = 512;
// the state after n more cells of steady travel
static int travel(int s, int c, int d, LL n) {
  const vector<int>& v = trav[d][s][c];
  ll k = v.size();
  return v[n < k ? n : k - per[d][s][c] + (n - k) % per[d][s][c]];
}
static void add(Tape& T, LL n) {
  T.size += (long double)n;
  T.since += n;
  if (T.size < 1e36L) T.steps += n;
}
static string haltWord;
static void show(const Tape& T, const vector<string>& log) {
  for (const string& e : log) {
    printf("%s %.3Lg", e.c_str(), T.size);
    if (e[0] == 'B') {
      printf(" |");
      for (int j = T.i; j >= 0 && j > T.i - 25 && j + 1 < (int)T.gap.size(); j--)
        printf(" %s:%s", str(T.gap[j + 1]).c_str(), word[T.cl[j]].substr(0, 3000).c_str());
    }
    puts("");
  }
}
// The last meetings, to find a cycle.  When the last P meetings repeat the P before them (same clusters, sides, states), every
// gap has changed by a fixed amount.  If these are multiples of the travel period, the next P meetings are the same again, as
// long as every gap has room for the meetings (need); so many cycles can be made at once.
struct Ev { int i, w, s; LL gl, gr; int nl, nr; LL since; };
static vector<Ev> hist;
static vector<uint64_t> hsum{0}, hpow{1};  // rolling hashes of the meetings, to compare two stretches quickly
static unordered_map<ll, vector<int>> occ;
static void forget() {
  if (hist.size() < 64) for (auto& e : hist) occ.erase((((ll)e.w * 24 + e.s) << 16) + e.i);
  else occ.clear();
  hist.clear();
  hsum.resize(1);
}
static void record(const Ev& e) {
  occ[(((ll)e.w * 24 + e.s) << 16) + e.i].push_back(hist.size());
  hist.push_back(e);
  const uint64_t B = 0x9E3779B97F4A7C15ull | 5;
  uint64_t x = ((uint64_t)e.w * 24 + e.s) * 1000003 + e.i + 1;
  hsum.push_back(hsum.back() * B + (x ^ (x >> 29)) * 0xBF58476D1CE4E5B9ull);
  if (hpow.size() < hsum.size()) hpow.push_back(hpow.back() * B);
}
static bool tryJump(Tape& T, const Ev& e) {
  int n = hist.size(), K = T.cl.size();
  auto it = occ.find((((ll)e.w * 24 + e.s) << 16) + e.i);
  if (it == occ.end()) return false;
  auto& oc = it->second;
  int tries = 0;
  for (int z = (int)oc.size() - 1; z >= 0 && tries < 12; z--, tries++) {
    int P = n - oc[z];
    if (2 * P > n) break;
    if (hsum[n] - hsum[n - P] * hpow[P] != hsum[n - P] - hsum[n - 2 * P] * hpow[P]) continue;
    if ((hist[n - 1].gl - hist[n - 1 - P].gl) % LCM || (hist[n - 1].gr - hist[n - 1 - P].gr) % LCM) continue;
    bool ok = true;
    for (int y = 0; y < P && ok; y++) {
      const Ev &A = hist[n - 1 - y], &B = hist[n - 1 - y - P];
      ok = A.i == B.i && A.w == B.w && A.s == B.s;
    }
    if (!ok) continue;
    map<int, LL> d;
    LL m = -1;
    for (int y = 0; y < P && ok; y++) {
      const Ev &A = hist[n - 1 - y], &B = hist[n - 1 - y - P];
      for (int q = 0; q < 2; q++) {
        int g = A.i + q;
        if (g == 0 || g == K) continue;
        LL x = q ? A.gr : A.gl, dx = x - (q ? B.gr : B.gl);
        if (dx % LCM) ok = false;
        d[g] = dx;
        if (dx < 0) { LL k = (x - (q ? A.nr : A.nl)) / -dx; if (m < 0 || k < m) m = k; }
      }
    }
    if (!ok) continue;
    if (m < 0) { puts("a cycle without end: the machine never halts"); exit(0); }
    if (m < 1) return false;
    LL c1 = T.since - hist[n - P].since, c0 = hist[n - P].since - hist[n - 2 * P].since;
    long double fm = m, ds = fm * (long double)c1 + (long double)(c1 - c0) * (fm * (fm + 1) / 2);
    if (T.size + ds < 1e36L) T.steps += m * c1 + (c1 - c0) * (m * (m + 1) / 2);
    T.size += ds;
    for (auto& x : d) T.gap[x.first] += m * x.second;
    T.jumps++;
    forget();
    return true;
  }
  return false;
}

static vector<string> wordsOf(const Tape& T) {
  vector<string> z;
  for (int x : T.cl) z.push_back(word[x]);
  return z;
}
static void clean(Tape& T) {  // forget the meetings and the words that are not on the tape, to save memory
  const vector<string> z = wordsOf(T);
  word.clear(), wordCells = 0, wid.clear(), pieces.clear(), memo.assign(memo.size(), -1), forget();
  for (size_t j = 0; j < z.size(); j++) T.cl[j] = wordId(z[j]);
}
static bool step(Tape& T) {  // false: halts
  if ((word.size() > 150000 || wordCells > 200000000) && T.cl.size() < 50000) clean(T);
  int i = T.i, K = T.cl.size();
  bool lb = i == 0, rb = i == K - 1;
  size_t key = (((((size_t)T.cl[i] * 2 + T.side) * 6 + T.s) * 2 + T.flip) * 2 + lb) * 2 + rb;
  if (key >= memo.size()) memo.resize(96 * (word.size() + 1000), -1);
  int len = word[T.cl[i]].size();
  if (memo[key] < 0) {
    const string a = word[T.cl[i]];
    vector<char> t(len + 2 * CTX);
    for (int x = 0; x < len; x++) t[CTX + x] = a[x] - '0';
    for (int k = 1; k <= CTX; k++) {
      // the gap just crossed has the cell next to the cluster equal to the cluster's border cell
      t[CTX - k] = lb ? 0 : ((k & 1) == (T.side == 0 && T.flip)) ? t[CTX] : 1 - t[CTX];
      t[CTX + len - 1 + k] = rb ? 0 : ((k & 1) == (T.side == 1 && T.flip)) ? t[CTX + len - 1] : 1 - t[CTX + len - 1];
    }
    Piece q = runPiece(t, CTX, CTX + len - 1, T.side == 0 ? CTX : CTX + len - 1, T.s, lb, rb);
    pieces.push_back(q);
    memo[key] = pieces.size() - 1;
  }
  const Piece& q = pieces[memo[key]];
  T.meetings++;
  if (watchA >= 0) {
    ;  // places are counted: no jumps
  } else if (q.kind == EXIT && (lb || CTX - q.lo <= T.gap[i]) && (rb || q.hi - (CTX + len - 1) <= T.gap[i + 1])) {
    Ev e{i, T.cl[i], (T.s * 2 + T.side) * 2 + T.flip, T.gap[i], T.gap[i + 1], CTX - q.lo, q.hi - (CTX + len - 1), T.since};
    if (tryJump(T, e)) return true;
    if (hist.size() > 400000) forget();
    record(e);
    if (q.w.size() != 1) forget();
  } else forget();
  auto place = [&](const Piece& q, int a, int b, int L, int R) {  // clusters a..b were cells L..R
    bool LB = a == 0, RB = b == (int)T.cl.size() - 1;
    LL gl = T.gap[a], gr = T.gap[b + 1], dist;
    int m = q.w.size();
    if (q.out == 0) dist = gr - (q.from - R - 1); else dist = gl - (L - 1 - q.from);
    if (m == 0) {
      T.cl.erase(T.cl.begin() + a, T.cl.begin() + b + 1);
      T.gap.erase(T.gap.begin() + a, T.gap.begin() + b + 1);
      T.gap[a] = gl + gr + (R - L + 1);
    } else {
      if (m != b - a + 1) {
        if (m > b - a + 1) {
          T.cl.insert(T.cl.begin() + a, m - (b - a + 1), 0);
          T.gap.insert(T.gap.begin() + a, m - (b - a + 1), 0);
        } else {
          T.cl.erase(T.cl.begin() + a, T.cl.begin() + a + (b - a + 1 - m));
          T.gap.erase(T.gap.begin() + a, T.gap.begin() + a + (b - a + 1 - m));
        }
      }
      for (int j = 0; j < m; j++) T.cl[a + j] = q.w[j];
      for (int j = 1; j < m; j++) T.gap[a + j] = q.a[j] - q.b[j - 1] - 1;
      T.gap[a] = LB ? 0 : gl + (q.a[0] - L);
      T.gap[a + m] = RB ? 0 : gr + (R - q.b[m - 1]);
    }
    T.i = q.out == 0 ? a + m : a - 1;
    T.side = q.out;
    T.s = travel(q.st, q.rd, q.out, dist);
    T.flip = q.flip;
    for (int z = 0; z < 3; z++) T.seen[z] += q.st3[z];
    if (logPairs) show(T, q.log);
    add(T, (LL)q.steps + dist);
  };
  if (q.kind == EXIT && (lb || CTX - q.lo <= T.gap[i]) && (rb || q.hi - (CTX + len - 1) <= T.gap[i + 1])) {
    if (q.w.size() != 1) {
      place(q, i, i, CTX, CTX + len - 1);
      return true;
    }
    LL dist = q.out == 0 ? T.gap[i + 1] - (q.from - CTX - len) : T.gap[i] - (CTX - 1 - q.from);
    T.cl[i] = q.w[0];
    if (!lb) T.gap[i] += q.a[0] - CTX;
    if (!rb) T.gap[i + 1] += CTX + len - 1 - q.b[0];
    T.i = q.out == 0 ? i + 1 : i - 1;
    T.side = q.out;
    T.s = travel(q.st, q.rd, q.out, dist);
    T.flip = q.flip;
    for (int z = 0; z < 3; z++) T.seen[z] += q.st3[z];
    if (logPairs) show(T, q.log);
    add(T, (LL)q.steps + dist);
    return true;
  }
  // a gap is too short, or the head halts: run the clusters a..b as one piece, single cells
  T.joins++;
  int a = i, b = i;
  if (!lb && (q.kind != EXIT || CTX - q.lo > T.gap[i])) a--;
  if (!rb && (q.kind != EXIT || q.hi - (CTX + len - 1) > T.gap[i + 1])) b++;
  while (true) {
    bool LB = a == 0, RB = b == K - 1;
    const int C = 4096;
    int cl = LB ? C : min<LL>(C, T.gap[a]), cr = RB ? C : min<LL>(C, T.gap[b + 1]);
    vector<char> t(cl, 0);
    int p = 0;
    for (int j = a; j <= b; j++) {
      const string& w = word[T.cl[j]];
      if (j > a) {
        LL g0 = T.gap[j];
        if (g0 > 100000000) { puts("join over a long gap"); exit(3); }
        ll g = g0;
        int first = w[0] - '0', x = j == i && T.side == 0 && T.flip ? first : 1 - first;
        size_t z = t.size();
        t.resize(z + g);
        for (ll y = 0; y < g; y++) t[z + g - 1 - y] = (y & 1) ? 1 - x : x;
      }
      if (j == i) p = T.side == 0 ? t.size() : t.size() + w.size() - 1;
      for (char ch : w) t.push_back(ch - '0');
    }
    int R = t.size() - 1;
    t.resize(R + 1 + cr, 0);
    for (int k = 1; k <= cl; k++) t[cl - k] = LB ? 0 : ((k & 1) == (a == i && T.side == 0 && T.flip)) ? t[cl] : 1 - t[cl];
    for (int k = 1; k <= cr; k++) t[R + k] = RB ? 0 : ((k & 1) == (b == i && T.side == 1 && T.flip)) ? t[R] : 1 - t[R];
    vector<char> t0 = t;
    Piece q = runPiece(t, cl, R, p, T.s, LB, RB);
    if (q.kind == HALT) {
      T.steps += q.steps + 1;
      haltWord.clear();
      for (int x = max(0, min(p, q.from) - 60); x < (int)t0.size() && x < max(p, q.from) + 60; x++) {
        if (x == p) haltWord += string(1, 'A' + T.s) + (T.side == 0 ? ">" : "<");
        haltWord += char('0' + t0[x]);
      }
      return false;
    }
    if (q.kind == EDGE) {
      if (q.edge == 0) { if (LB) { throw 3; } a--; }
      else { if (RB) { throw 3; } b++; }
      continue;
    }
    place(q, a, b, cl, R);
    return true;
  }
}
static string cells(const Tape& T, ll& head) {
  head = 0;
  string o;
  for (size_t j = 0; j < T.cl.size(); j++) {
    const string& w = word[T.cl[j]];
    if (j) {
      int first = w[0] - '0', x = (int)j == T.i && T.side == 0 && T.flip ? first : 1 - first;
      string z(T.gap[j], '0');
      for (ll y = 0; y < T.gap[j]; y++) z[T.gap[j] - 1 - y] = char('0' + ((y & 1) ? 1 - x : x));
      o += z;
    }
    if ((int)j == T.i) head = T.side == 0 ? o.size() : o.size() + w.size() - 1;
    o += w;
  }
  return o;
}
struct Plain {
  vector<char> t;
  ll p, k = 0, M;
  int s = 0;
  Plain(ll m) : t(2 * m, 0), p(m), M(m) {}
  void step() { int c = t[p]; t[p] = W[s][c]; p += D[s][c]; s = N[s][c]; k++; }
};
static Tape startAt(ll k0) {  // the first time after step k0 that the head stands left of every 1
  Plain P(1 << 16);
  while (P.k < k0) {
    if (P.p < 9 || P.p > 2 * P.M - 9 || N[P.s][(int)P.t[P.p]] < 0) { puts("no start found"); exit(5); }
    P.step();
  }
  ll f = 0, l;
  while (true) {
    while (f > 0 && P.t[f - 1]) f--;
    if (P.p < f) f = P.p;
    while (!P.t[f]) f++;
    if (P.p < f) break;
    if (P.k > 8 * k0 + 1000000 || P.p < 9 || P.p > 2 * P.M - 9) { puts("the head is never left of every 1: try the mirrored machine"); exit(5); }
    int c0 = P.t[P.p];
    if (N[P.s][c0] < 0) { puts("halts at the start"); exit(5); }
    P.step();
  }
  for (l = 2 * P.M - 1; !P.t[l];) l--;
  Tape T;
  vector<pair<ll, ll>> iv{{P.p, P.p}};
  for (ll x = P.p; x <= l; x++)
    if (P.t[x] == P.t[x + 1]) {
      if (x - iv.back().second - 1 < SPLIT) iv.back().second = x + 1;
      else iv.push_back({x, x + 1});
    }
  iv.back().second = max(l, iv.back().first);
  for (size_t j = 0; j < iv.size(); j++) {
    string z;
    for (ll y = iv[j].first; y <= iv[j].second; y++) z += char('0' + P.t[y]);
    T.gap.push_back(j ? iv[j].first - iv[j - 1].second - 1 : 0);
    T.cl.push_back(wordId(z));
  }
  T.gap.push_back(0);
  T.s = P.s;
  T.steps = P.k;
  return T;
}
static Tape start() {  // with at least four clusters
  for (ll k0 = 20000;; k0 *= 4) {
    Tape T = startAt(k0);
    if (T.cl.size() >= 4 || k0 > 20000000) return T;
  }
}
static string show(const Tape& T) {
  string o;
  for (size_t j = 0; j < T.cl.size(); j++) {
    if (j) o += " " + str(T.gap[j]) + " ";
    if ((int)j == T.i) o += T.side ? "<" : ">";
    o += word[T.cl[j]];
  }
  return o;
}
static void save(const Tape& T, const string& f) {
  ofstream o(f + ".tmp");
  o << str(T.steps) << " " << T.i << " " << T.side << " " << T.s << " " << T.flip << " " << T.meetings << " " << T.joins << " " << T.cl.size() << "\n";
  for (size_t j = 0; j < T.cl.size(); j++) o << str(T.gap[j]) << " " << word[T.cl[j]] << "\n";
  o.close();
  rename((f + ".tmp").c_str(), f.c_str());
}
static bool load(Tape& T, const string& f) {
  ifstream in(f);
  string st;
  size_t k;
  if (!(in >> st >> T.i >> T.side >> T.s >> T.flip >> T.meetings >> T.joins >> k)) return false;
  T.steps = parse(st);
  T.cl.clear();
  T.gap.clear();
  for (size_t j = 0; j < k; j++) {
    string g;
    string w;
    if (!(in >> g >> w)) { puts("bad checkpoint"); exit(4); }
    T.gap.push_back(parse(g));
    T.cl.push_back(wordId(w));
  }
  T.gap.push_back(0);
  return true;
}
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static void line(const Tape& T, const char* what) {
  printf("%s step %s size %.3Le jumps %lld meetings %lld joins %lld kinds %zu words %zu clusters %zu\n", what, str(T.steps).c_str(), T.size, T.jumps, T.meetings,
         T.joins, pieces.size(), word.size(), T.cl.size());
  fflush(stdout);
}
static int run(int c, char** v) {
  if (c < 3 || !readMachine(v[1])) return puts("see the comment at the top"), 2;
  c--, v++;
  string m = c > 1 ? v[1] : "";
  if (m == "run" || m == "check") {
    LL end = (LL)strtold(v[2], 0);
    string f = c > 3 ? v[3] : "";
    double tl = c > 4 ? atof(v[4]) : 1e18, t0 = now(), ts = t0;
    Tape T = start();
    if (f.size()) load(T, f);
    long double next = 1e6L, fend = strtold(v[2], 0);
    if (T.size == 0) T.size = T.steps;
    (void)end;
    while (next <= T.size) next *= 10;
    while (T.size < fend) {
      if (!step(T)) {
        line(T, "HALT");
        puts(haltWord.c_str());
        if (f.size()) { ofstream(f + ".halt") << str(T.steps) << "\n" << haltWord << "\n"; }
        return 0;
      }
      if (T.size >= next) { line(T, "at"); while (next <= T.size) next *= 10; }
      if ((T.meetings & 0xfff) == 0) {
        double t = now();
        if (f.size() && t - ts > 30) save(T, f), ts = t;
        if (t - t0 > tl) break;
      }
    }
    if (f.size()) save(T, f);
    line(T, "end");
    if (m == "run") puts(show(T).substr(0, 1500).c_str());
    if (m == "check") {
      ll h = 0;
      string a = cells(T, h);
      size_t x = a.find('1'), y = a.rfind('1');
      printf("meetings: state %c head %lld from the first 1, %zu cells, hash %zu\n", 'A' + T.s, h - (ll)x, y - x + 1,
             hash<string>()(a.substr(x, y - x + 1)));
      Plain P(1 << 22);
      while (P.k < (ll)T.steps) P.step();
      string b(P.t.size(), '0');
      for (size_t z = 0; z < b.size(); z++) b[z] = char('0' + P.t[z]);
      size_t x2 = b.find('1'), y2 = b.rfind('1');
      printf("plain:    state %c head %lld from the first 1, %zu cells, hash %zu\n", 'A' + P.s, P.p - (ll)x2, y2 - x2 + 1,
             hash<string>()(b.substr(x2, y2 - x2 + 1)));
      bool ok = P.s == T.s && P.p - (ll)x2 == h - (ll)x && a.substr(x, y - x + 1) == b.substr(x2, y2 - x2 + 1);
      puts(ok ? "EQUAL" : "DIFFERENT");
      return !ok;
    }
    return 0;
  }
  if (m == "stages") {  // stages AC PT TENS N SEED PER SECONDS: N made-up tapes from the run at step PT (N = 0: the run itself, from the start),
    // each followed for TENS tenfolds of steps; how often the watched places come, per tenfold
    watchA = v[2][0] - 'A', watchC = v[2][1] - 'A';
    LL pt = (LL)strtold(v[3], 0);
    int tens = atoi(v[4]), n = atoi(v[5]), seed = atoi(v[6]), per = atoi(v[7]);
    double tl = atof(v[8]), t0 = now();
    logPairs = c > 9;
    vector<array<ll, 5>> tab(40);
    Tape T0 = start();
    while (n && T0.steps < pt) if (!step(T0)) return puts("halts"), 0;
    int done = 0;
    const vector<string> words0 = wordsOf(T0);
    for (int k = 0; k < max(n, 1) && now() - t0 < tl; k++) {
      mt19937_64 rg((ll)seed * 1000003 + k);
      Tape T = T0;
      for (size_t j = 0; j < T.cl.size(); j++) T.cl[j] = wordId(words0[j]);
      for (size_t j = 1; n && j < T.cl.size(); j++)
        if (T.gap[j] > 40) {
          LL g = T.gap[j], h = (LL)((long double)g * (0.5 + (rg() % 1000) / 1000.0));
          h += ((g - h) % per + per) % per;
          if (h > SPLIT) T.gap[j] = h;
        }
      for (int z = 0; z < 3; z++) T.seen[z] = 0;
      LL lim = n ? pt : (LL)T.steps;
      bool ok = true;
      vector<array<ll, 5>> one;
      try {
        if (!n) lim = 100000, one.push_back({});
        if (!n) while (ok && T.steps < lim) ok = step(T);
        for (int d = 0; d < tens && ok; d++) {
          ll b[3] = {T.seen[0], T.seen[1], T.seen[2]};
          lim *= 10;
          while (ok && T.steps < lim && (n || now() - t0 < tl)) ok = step(T);
          one.push_back({1, T.seen[0] - b[0], T.seen[1] - b[1], T.seen[2] - b[2], !ok});
          if (!n) printf("to %s: S1 %lld S2 %lld S3 %lld%s\n", str(T.steps).c_str(), T.seen[0], T.seen[1], T.seen[2], ok ? "" : " HALT");
          if (!ok) printf("tape %d halts at step %s: %s\n", k, str(T.steps).c_str(), haltWord.c_str());
          fflush(stdout);
        }
      } catch (int) { continue; }
      if (n) for (size_t d = 0; d < one.size(); d++) for (int z = 0; z < 5; z++) tab[d][z] += one[d][z];
      done++;
    }
    if (n) for (int d = 0; d < tens; d++)
      printf("from %s x10^%d to x10^%d: tapes %lld S1 %lld S2 %lld S3 %lld halts %lld\n", str(pt).c_str(), d, d + 1, tab[d][0], tab[d][1], tab[d][2], tab[d][3], tab[d][4]);
    return 0;
  }
  if (m == "tapes") {
    LL pt = (LL)strtold(v[2], 0), len = (LL)strtold(v[3], 0);
    int n = atoi(v[4]), seed = atoi(v[5]), per = atoi(v[6]);
    Tape T0 = start();
    while (T0.steps < pt) step(T0);
    int halts = 0;
    const vector<string> words0 = wordsOf(T0);
    for (int k = 0; k < n; k++) {
      mt19937_64 rg((ll)seed * 1000003 + k);
      Tape T = T0;
      for (size_t j = 0; j < T.cl.size(); j++) T.cl[j] = wordId(words0[j]);
      for (size_t j = 1; j < T.cl.size(); j++)
        if (T.gap[j] > 40) {
          LL g = T.gap[j], h = (LL)((long double)g * (0.5 + (rg() % 1000) / 1000.0));
          h += ((g - h) % per + per) % per;
          if (h > SPLIT) T.gap[j] = h;
        }
      forget();
      Tape T1 = T;
      bool ok = true;
      while (ok && T.steps < pt + len) ok = step(T);
      if (k % 100 == 99) fprintf(stderr, "%d done\n", k + 1);
      if (k % 10 == 9) fprintf(stderr, "%d done\n", k + 1);
      if (!ok) printf("tape %d halts %s steps later: %s\n", k, str(T.steps - T1.steps).c_str(), haltWord.c_str()), halts++, fflush(stdout);
      if (!ok && T.steps - T1.steps < 1000000000) {  // the same tape on the plain machine
        ll h = 0;
        string a = cells(T1, h);
        Plain P(max<ll>(1 << 20, 4 * a.size()));
        for (size_t x = 0; x < a.size(); x++) P.t[P.M + x] = a[x] - '0';
        P.p = P.M + h;
        P.s = T1.s;
        while (P.k < 1000000000 && N[P.s][(int)P.t[P.p]] >= 0) P.step();
        printf("   plain machine: %s\n", P.k + 1 == (ll)(T.steps - T1.steps) ? "halts at the same step" : "DIFFERENT");
      }
    }
    printf("%d tapes, %d halt\n", n, halts);
    return 0;
  }
  if (m == "soup") {  // soup STEPS N SEED MODE: head at the left end in state E, random list; MODE 0: gaps odd between 00s, 1: any parity
    LL len = (LL)strtold(v[2], 0);
    int bad = 0; int n = atoi(v[3]), seed = atoi(v[4]), mode = atoi(v[5]), halts = 0;
    int big = c > 6 ? atoi(v[6]) : 40;
    for (int k = 0; k < n; k++) {
      mt19937_64 rg((ll)seed * 1000003 + k);
      Tape T;
      int sep = 2 + rg() % 8;
      T.cl.push_back(wordId("0"));
      T.gap.push_back(0);
      // consecutive clusters need a gap whose parity fits their border cells: build the cells instead
      string cells = "0";
      for (int j = 0; j <= sep; j++) {
        int g = 1 + rg() % big;
        if (mode == 0) g = 2 * g;
        // g alternating cells after the last one
        for (int y = 0; y < g; y++) cells += cells.back() == '0' ? '1' : '0';
        if (j < sep) cells += cells.back();
      }
      while (cells.size() && cells.back() == '0') cells.pop_back();
      // clusters from the cells
      T.cl.clear(); T.gap.clear();
      vector<pair<int, int>> iv{{0, 0}};
      for (int x = 0; x + 1 < (int)cells.size(); x++)
        if (cells[x] == cells[x + 1]) {
          if (x - iv.back().second - 1 < SPLIT) iv.back().second = x + 1; else iv.push_back({x, x + 1});
        }
      { int last = cells.size(); if (last - iv.back().second - 1 < SPLIT) iv.back().second = last - 1; else iv.push_back({last, last}); }
      cells += '0';
      for (size_t j = 0; j < iv.size(); j++) {
        T.cl.push_back(wordId(cells.substr(iv[j].first, iv[j].second - iv[j].first + 1)));
        T.gap.push_back(j ? iv[j].first - iv[j - 1].second - 1 : 0);
      }
      T.gap.push_back(0);
      if (T.cl.size() < 2) continue;
      T.s = 4; T.side = 0; T.i = 0; T.flip = 1; T.steps = 0;
      forget();
      bool ok = true;
      try { while (ok && T.steps < len) ok = step(T); } catch (int) { ok = true; bad++; }
      if (!ok) printf("list %d halts after %s: %s   from %s\n", k, str(T.steps).c_str(), haltWord.c_str(), cells.substr(0, 2000).c_str()), halts++;
    }
    printf("%d bad ", bad), printf("%d lists, %d halt, kinds %zu words %zu\n", n, halts, pieces.size(), word.size());
    return 0;
  }
  puts("see the comment at the top");
  return 2;
}

int main(int c, char** v) {
  try {
    return run(c, v);
  } catch (int) {  // the head left the known cells at the blank edge: this machine needs a longer look at its ends
    puts("not possible for this machine: blank edge too short");
    return 3;
  }
}
