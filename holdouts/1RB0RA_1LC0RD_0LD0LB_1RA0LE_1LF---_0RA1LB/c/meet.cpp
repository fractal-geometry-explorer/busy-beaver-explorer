// 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB, simulated meeting by meeting. Exact.
//
//   g++ -O2 -std=c++17 -o meet meet.cpp
//   ./meet run STEPS [CHECKPOINT] [SECONDS]      run from blank tape, or from the checkpoint file, which is updated
//   ./meet check STEPS                           the same, then print state, head and a hash of the whole tape, and do
//                                                the same with a plain simulator
//   ./meet tapes PT STEPS N SEED PER             N made-up tapes: the run at step PT with every gap above 40 cells changed at
//                                                random by a multiple of PER (even), each run for STEPS more steps
// run also prints every visit to the countdown 00(10)^m 1 at the right end (README, section "The countdown"); tapes counts them.
//
// The tape is a background 0101... in which some spots have two equal cells side by side. Spots fewer than SPLIT cells
// apart form a cluster. The tape is kept as a list of clusters (their cells) and gaps (numbers of alternating cells).
// The head crosses a gap in a fixed rhythm: to the right with period 4 (A A B D), to the left with period 2 (B C), and it
// leaves the gap alternating, with 0 and 1 exchanged (so it now fits the cluster it left, not the one it comes to). What happens at a cluster (a meeting) depends only on its cells, the
// side and the state, as long as the head stays inside the alternating cells around it; so each meeting is run once, on
// single cells, and remembered. If a gap is too short for that, the cells of both clusters are run as one piece.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 LL;
static const int W[6][2] = {{1, 0}, {1, 0}, {0, 0}, {1, 0}, {1, 1}, {0, 1}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {-1, 0}, {1, -1}};
static const int N[6][2] = {{1, 0}, {2, 3}, {3, 1}, {0, 4}, {5, -1}, {0, 1}};
static const int SPLIT = 20;
// the steady rhythms on the alternating background; each set is closed (checked in main)
static bool goR(int s, int r) { return s == 0 || (s == 1 && r == 1) || (s == 3 && r == 0); }
static bool goL(int s, int r) { return (s == 1 && r == 0) || (s == 2 && r == 1); }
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
static unordered_map<string, int> wid;
static int wordId(const string& s) {
  auto it = wid.find(s);
  if (it != wid.end()) return it->second;
  word.push_back(s);
  return wid[s] = word.size() - 1;
}
enum { EXIT, HALT, EDGE };
// a piece of tape after the head has left it
struct Piece {
  int kind;           // EXIT, HALT or EDGE (the cells given around it were not enough: edge = side)
  int edge;
  int out;            // 0: leaves to the right, 1: to the left
  int st, rd;         // state and symbol read when it leaves
  int from;           // cell where the steady travel starts
  int lo, hi;         // outermost cells whose value matters
  ll steps;
  vector<int> w;      // clusters left behind
  vector<int> a, b;   // their first and last cells
};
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
    int c = t[p];
    if (N[s][c] < 0) { q.kind = HALT; q.steps = k; q.from = p; return q; }
    t[p] = W[s][c];
    p += D[s][c];
    s = N[s][c];
    if (++k > LIMIT) { puts("a meeting without end?"); exit(3); }
  }
  q.kind = EXIT; q.steps = k; q.st = s; q.rd = t[p]; q.from = p;
  q.lo = min(lo, q.out ? p : lo) - 1;
  q.hi = max(hi, q.out ? hi : p) + 1;
  if (q.out == 0) for (int i = p; i < n; i++) t[i] ^= 1;
  else for (int i = p; i >= 0; i--) t[i] ^= 1;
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
  vector<ll> gap;  // gap[i] is left of cluster i; gap[0] and the last one are unused
  int i = 0, side = 0, s = 0;  // the head has just come to cluster i: on its first cell (side 0) or its last (side 1)
  LL steps = 0;
  ll meetings = 0, joins = 0;
};
static vector<int> memo;  // by word, side, state and blank ends; -1: not run yet
static vector<Piece> pieces;
static const int CTX = 512;
// the state after n more cells of steady travel
static int travel(int s, int c, ll n) {
  for (int y = n % 4; y > 0; y--) { s = N[s][c]; c ^= 1; }
  return s;
}
static string haltWord;
// the countdown at the right end: how often the head came from the left to the last cluster 00(10)^m 1, in state A or D
static ll countdown[2][64];
static bool showCount = false;
static void atRightEnd(const Tape& T) {
  const string& w = word[T.cl.back()];
  size_t n = w.size();
  if (T.side || n < 3 || n % 2 == 0 || w[0] != '0' || w[1] != '0' || (T.s != 0 && T.s != 3)) return;
  for (size_t j = 2; j < n; j++)
    if (w[j] != (j % 2 ? '0' : '1')) return;
  size_t m = (n - 3) / 2;
  if (m < 64) countdown[T.s == 3][m]++;
  if (showCount) printf("  step %s: state %c at 00(10)^%zu 1\n", str(T.steps).c_str(), 'A' + T.s, m);
}
static bool step(Tape& T) {  // false: halts
  int i = T.i, K = T.cl.size();
  bool lb = i == 0, rb = i == K - 1;
  size_t key = ((((size_t)T.cl[i] * 2 + T.side) * 6 + T.s) * 2 + lb) * 2 + rb;
  if (key >= memo.size()) memo.resize(48 * (word.size() + 1000), -1);
  int len = word[T.cl[i]].size();
  if (memo[key] < 0) {
    const string a = word[T.cl[i]];
    vector<char> t(len + 2 * CTX);
    for (int x = 0; x < len; x++) t[CTX + x] = a[x] - '0';
    for (int k = 1; k <= CTX; k++) {
      // the gap just crossed has the cell next to the cluster equal to the cluster's border cell
      t[CTX - k] = lb ? 0 : ((k & 1) == (T.side == 0)) ? t[CTX] : 1 - t[CTX];
      t[CTX + len - 1 + k] = rb ? 0 : ((k & 1) == (T.side == 1)) ? t[CTX + len - 1] : 1 - t[CTX + len - 1];
    }
    Piece q = runPiece(t, CTX, CTX + len - 1, T.side == 0 ? CTX : CTX + len - 1, T.s, lb, rb);
    pieces.push_back(q);
    memo[key] = pieces.size() - 1;
  }
  const Piece& q = pieces[memo[key]];
  T.meetings++;
  if (rb) atRightEnd(T);
  auto place = [&](const Piece& q, int a, int b, int L, int R) {  // clusters a..b were cells L..R
    bool LB = a == 0, RB = b == (int)T.cl.size() - 1;
    ll gl = T.gap[a], gr = T.gap[b + 1], dist;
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
    T.s = travel(q.st, q.rd, dist);
    T.steps += q.steps + dist;
  };
  if (q.kind == EXIT && (lb || CTX - q.lo <= T.gap[i]) && (rb || q.hi - (CTX + len - 1) <= T.gap[i + 1])) {
    if (q.w.size() != 1) {
      place(q, i, i, CTX, CTX + len - 1);
      return true;
    }
    ll dist = q.out == 0 ? T.gap[i + 1] - (q.from - CTX - len) : T.gap[i] - (CTX - 1 - q.from);
    T.cl[i] = q.w[0];
    if (!lb) T.gap[i] += q.a[0] - CTX;
    if (!rb) T.gap[i + 1] += CTX + len - 1 - q.b[0];
    T.i = q.out == 0 ? i + 1 : i - 1;
    T.side = q.out;
    T.s = travel(q.st, q.rd, dist);
    T.steps += q.steps + dist;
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
    int cl = LB ? C : min<ll>(C, T.gap[a]), cr = RB ? C : min<ll>(C, T.gap[b + 1]);
    vector<char> t(cl, 0);
    int p = 0;
    for (int j = a; j <= b; j++) {
      const string& w = word[T.cl[j]];
      if (j > a) {
        ll g = T.gap[j];
        int first = w[0] - '0', x = j == i && T.side == 0 ? first : 1 - first;
        size_t z = t.size();
        t.resize(z + g);
        for (ll y = 0; y < g; y++) t[z + g - 1 - y] = (y & 1) ? 1 - x : x;
      }
      if (j == i) p = T.side == 0 ? t.size() : t.size() + w.size() - 1;
      for (char ch : w) t.push_back(ch - '0');
    }
    int R = t.size() - 1;
    t.resize(R + 1 + cr, 0);
    for (int k = 1; k <= cl; k++) t[cl - k] = LB ? 0 : ((k & 1) == (a == i && T.side == 0)) ? t[cl] : 1 - t[cl];
    for (int k = 1; k <= cr; k++) t[R + k] = RB ? 0 : ((k & 1) == (b == i && T.side == 1)) ? t[R] : 1 - t[R];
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
      if (q.edge == 0) { if (LB) { puts("blank edge too short"); exit(3); } a--; }
      else { if (RB) { puts("blank edge too short"); exit(3); } b++; }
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
      int first = w[0] - '0', x = (int)j == T.i && T.side == 0 ? first : 1 - first;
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
static Tape start() {  // the first time after step 20,000 that the head stands left of every 1
  Plain P(1 << 16);
  while (P.k < 20000) P.step();
  ll f, l;
  while (true) {
    for (f = 0; !P.t[f];) f++;
    if (P.p < f) break;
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
static string show(const Tape& T) {
  string o;
  for (size_t j = 0; j < T.cl.size(); j++) {
    if (j) o += " " + to_string(T.gap[j]) + " ";
    if ((int)j == T.i) o += T.side ? "<" : ">";
    o += word[T.cl[j]];
  }
  return o;
}
static void save(const Tape& T, const string& f) {
  ofstream o(f + ".tmp");
  o << str(T.steps) << " " << T.i << " " << T.side << " " << T.s << " " << T.meetings << " " << T.joins << " " << T.cl.size() << "\n";
  for (size_t j = 0; j < T.cl.size(); j++) o << T.gap[j] << " " << word[T.cl[j]] << "\n";
  o.close();
  rename((f + ".tmp").c_str(), f.c_str());
}
static bool load(Tape& T, const string& f) {
  ifstream in(f);
  string st;
  size_t k;
  if (!(in >> st >> T.i >> T.side >> T.s >> T.meetings >> T.joins >> k)) return false;
  T.steps = parse(st);
  T.cl.clear();
  T.gap.clear();
  for (size_t j = 0; j < k; j++) {
    ll g;
    string w;
    if (!(in >> g >> w)) { puts("bad checkpoint"); exit(4); }
    T.gap.push_back(g);
    T.cl.push_back(wordId(w));
  }
  T.gap.push_back(0);
  return true;
}
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static void line(const Tape& T, const char* what) {
  printf("%s step %s meetings %lld joins %lld kinds %zu words %zu clusters %zu\n", what, str(T.steps).c_str(), T.meetings,
         T.joins, pieces.size(), word.size(), T.cl.size());
  fflush(stdout);
}
int main(int c, char** v) {
  for (int s = 0; s < 6; s++)
    for (int r = 0; r < 2; r++) {
      if (goR(s, r) && !(D[s][r] == 1 && W[s][r] == 1 - r && goR(N[s][r], 1 - r))) return puts("rhythm"), 1;
      if (goL(s, r) && !(D[s][r] == -1 && W[s][r] == 1 - r && goL(N[s][r], 1 - r))) return puts("rhythm"), 1;
    }
  string m = c > 1 ? v[1] : "";
  if (m == "run" || m == "check") {
    LL end = (LL)strtold(v[2], 0);
    string f = c > 3 ? v[3] : "";
    showCount = m == "run";
    double tl = c > 4 ? atof(v[4]) : 1e18, t0 = now(), ts = t0;
    Tape T = start();
    if (f.size()) load(T, f);
    LL next = 1000000;
    while (next <= T.steps) next *= 10;
    while (T.steps < end) {
      if (!step(T)) {
        line(T, "HALT");
        puts(haltWord.c_str());
        if (f.size()) { ofstream(f + ".halt") << str(T.steps) << "\n" << haltWord << "\n"; }
        return 0;
      }
      if (T.steps >= next) line(T, "at"), next *= 10;
      if ((T.meetings & 0xfffff) == 0) {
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
  if (m == "tapes") {
    LL pt = (LL)strtold(v[2], 0), len = (LL)strtold(v[3], 0);
    int n = atoi(v[4]), seed = atoi(v[5]), per = atoi(v[6]);
    Tape T0 = start();
    while (T0.steps < pt) step(T0);
    int halts = 0;
    for (int k = 0; k < n; k++) {
      mt19937_64 rg((ll)seed * 1000003 + k);
      Tape T = T0;
      for (size_t j = 1; j < T.cl.size(); j++)
        if (T.gap[j] > 40) {
          ll g = T.gap[j], h = (ll)(g * (0.5 + (rg() % 1000) / 1000.0));
          h += ((g - h) % per + per) % per;
          if (h > SPLIT) T.gap[j] = h;
        }
      Tape T1 = T;
      bool ok = true;
      while (ok && T.steps < pt + len) ok = step(T);
      if (!ok) printf("tape %d halts %s steps later: %s\n", k, str(T.steps - T1.steps).c_str(), haltWord.c_str()), halts++;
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
    for (int m = 0; m < 64; m++)
      if (countdown[0][m] + countdown[1][m]) printf("00(10)^%d 1 at the right end: met in A %lld times, in D %lld times\n", m, countdown[0][m], countdown[1][m]);
    printf("%d tapes, %d halt\n", n, halts);
    return 0;
  }
  puts("see the comment at the top");
  return 2;
}
