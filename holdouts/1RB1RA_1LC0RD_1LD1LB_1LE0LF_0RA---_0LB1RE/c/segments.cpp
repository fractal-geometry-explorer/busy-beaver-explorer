// Exact accelerated simulator of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE (ten-rule form, lean/TenRules.lean).
//
// The tape left of the head is a list of maximal alternating pieces (length, how often), right of the head a list of
// runs of 1s with the 0s after them; equal pieces and equal groups of pieces are kept once with a count and crossed in
// one move.  When four stops at the right end repeat the same moves and every length and count changed by the same
// amount twice, `batch` repeats the change until a count would come near zero.  If nothing shrinks the change goes on
// for ever, and the program says FOREVER (it never did from states A, B or C).
//
//   g++ -O2 -std=c++17 -o segments segments.cpp
//   ./segments run A 1e13             from blank tape in state A
//   ./segments check A 1e9            against a direct simulation, cell for cell, at every stop not jumped over
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 LL;
struct Seg {
  ll len, c;
};
struct Run {
  ll a, b, c;
}; // a ones, b zeros
size_t lo_ = 0;
vector<Seg> L;
int top = 0; // bit of the last cell of L (if nonempty)
vector<Run> R;
LL steps = 0;
ll ncell = 0;
// groups: a Seg with len<0 stands for pats[-1-len] repeated c times (every member odd, >=3, starting and ending in 1)
vector<vector<Seg>> pats;
vector<LL> pA, pB, pC;
map<vector<pair<ll, ll>>, int> pid;
const int PM = 100000; // longest group looked for
int intern(const Seg *p, int g) {
  vector<pair<ll, ll>> k;
  for (int i = 0; i < g; i++) k.push_back({p[i].len, p[i].c});
  auto it = pid.find(k);
  if (it != pid.end()) return it->second;
  int id = pats.size();
  pid[k] = id;
  pats.push_back(vector<Seg>(p, p + g));
  LL a = 0, b = 0, c = 0;
  for (int i = 0; i < g; i++) {
    const Seg &x = p[i];
    if (x.len < 0) {
      int q = -1 - x.len;
      a += pA[q] * x.c;
      b += pB[q] * x.c;
      c += pC[q] * x.c;
    } else {
      a += (LL)x.c * (4 * (x.len - 3) + 5);
      b += (LL)x.c * (x.len + 2);
      c += (LL)x.c * x.len;
    }
  }
  pA.push_back(a);
  pB.push_back(b);
  pC.push_back(c);
  return id;
}
// index of completed items: reg[i] = key of L[i], previous item with the same hash, nearest group below
struct Reg {
  unsigned h;
  int prv;
  int grp;
};
vector<Reg> reg;
const int HS = 1 << 16;
vector<int> lastp(HS, -1);
size_t mn = 0;
static inline unsigned hk(const Seg &x) {
  return (((unsigned long long)x.len * 0x9E3779B97F4A7C15ULL) ^ ((unsigned long long)x.c * 0xC2B2AE3D27D4EB4FULL)) >>
         48;
}
static inline void low(size_t k) {
  if (k < mn) mn = k;
}
static inline void sync() {
  while (reg.size() > mn) {
    lastp[reg.back().h] = reg.back().prv;
    reg.pop_back();
  }
  for (size_t i = reg.size(); i < L.size(); i++) {
    unsigned h = hk(L[i]);
    if (i) h = (h * 31 + hk(L[i - 1])) & (HS - 1);
    int g = i ? (L[i - 1].len < 0 ? (int)i - 1 : reg[i - 1].grp) : -1;
    reg.push_back({h, lastp[h], g});
    lastp[h] = i;
  }
  mn = L.size();
}
static inline void touch() {
  low(L.size());
  if (L.size() <= lo_) lo_ = L.empty() ? 0 : L.size() - 1;
}
static inline bool same(const Seg *p, const Seg *q, int g) {
  for (int i = g - 1; i >= 0; i--)
    if (p[i].len != q[i].len || p[i].c != q[i].c) return false;
  return true;
}
static void collapse();
// L ops
static inline void segpush(ll len, ll c) {
  if (!L.empty() && L.back().len == len) L.back().c += c, lo_ = min(lo_, L.size() - 1);
  else L.push_back({len, c});
  low(L.size() - 1);
}
static void collapse() { // the top item is complete
  int n = L.size();
  if (n < 3 || !top) return;
  sync();
  for (int g = reg[n - 1].grp, t = 0; g >= 0 && t < 6; g = reg[g].grp, t++) {
    int p = n - 1 - g;
    auto &P = pats[-1 - L[g].len];
    if ((int)P.size() == p && same(&L[g + 1], &P[0], p)) {
      L[g].c++;
      L.resize(g + 1);
      touch();
      low(g);
      return;
    }
  }
  for (int j = reg[n - 1].prv, t = 0; j >= 0 && t < 5; j = reg[j].prv, t++) {
    int p = n - 1 - j;
    if (p < 2) continue;
    if (p > PM || n < 2 * p) break;
    if (!same(&L[n - p], &L[n - 2 * p], p)) continue;
    bool ok = true;
    for (int i = n - p; i < n; i++)
      if (L[i].len >= 0 && (L[i].len < 3 || !(L[i].len & 1))) {
        ok = false;
        break;
      }
    if (!ok) break;
    int id = intern(&L[n - p], p);
    L.resize(n - 2 * p);
    touch();
    segpush(-1 - id, 2);
    return;
  }
}
static void grouppush(ll len, ll c) {
  auto &P = pats[-1 - len];
  int p = P.size();
  while ((int)L.size() >= p && same(&L[L.size() - p], &P[0], p)) {
    L.resize(L.size() - p);
    touch();
    c++;
  }
  segpush(len, c);
}
static void explodeL() {
  Seg g = L.back();
  low(L.size() - 1);
  if (--L.back().c == 0) L.pop_back();
  auto &P = pats[-1 - g.len];
  for (auto &x : P) L.push_back(x);
  if (L.size() - P.size() <= lo_) lo_ = L.size() - P.size() ? L.size() - P.size() - 1 : 0;
}
static inline ll curpop() {
  Seg &s = L.back();
  ll l = s.len;
  if (--s.c == 0) L.pop_back();
  else low(L.size() - 1);
  touch();
  if (L.size() <= lo_) lo_ = L.empty() ? 0 : L.size() - 1;
  return l;
}
static inline void pushbit(int b) {
  if (L.empty()) {
    if (b) {
      L.push_back({1, 1});
      top = 1;
    } else {
      L.push_back({1, 1});
      top = 0;
    }
    return;
  }
  if (b == top) segpush(1, 1);
  else {
    ll l = curpop();
    segpush(l + 1, 1);
    top = b;
  }
}
static inline void pushalt(ll k) { // k more alternating cells
  if (!k) return;
  if (L.empty()) {
    pushbit(!top);
    k--;
  }
  if (k) {
    ll l = curpop();
    if (!L.empty() && L.back().len != l + k) collapse();
    segpush(l + k, 1);
    if (k & 1) top ^= 1;
  }
}
static inline void popalt(ll k) { // remove k<=len cells of last seg
  ll l = curpop();
  if (l > k) {
    segpush(l - k, 1);
    if (k & 1) top ^= 1;
  } else { // start bit = bit of next seg's end
    if ((l - 1) & 1) top ^= 1;
  }
}
static inline int peek() { return L.empty() ? 0 : top; }
static inline void popcell() {
  if (!L.empty()) popalt(1);
}
// R ops
static inline void rp0(ll k) {
  if (!R.empty() && R.back().a == 0) {
    R.back().b += k;
  } else R.push_back({0, k, 1});
}
static inline void norm() {
  int n = R.size();
  if (n >= 2 && R[n - 1].a == R[n - 2].a && R[n - 1].b == R[n - 2].b) {
    R[n - 2].c += R[n - 1].c;
    R.pop_back();
  }
}
static void explodeR() {
  Run g = R.back();
  if (--R.back().c == 0) R.pop_back();
  auto &P = pats[-1 - g.a];
  for (int i = P.size() - 1; i >= 0; i--) R.push_back({P[i].len < 0 ? P[i].len : P[i].len - 2, 2, P[i].c});
}
static inline void single() {
  while (R.back().a < 0) explodeR();
  if (R.back().c > 1) {
    Run r = R.back();
    R.back().c--;
    r.c = 1;
    R.push_back(r);
  }
}
static inline void push0(ll k) {
  if (R.empty()) return;
  if (R.back().a == 0) {
    single();
    R.back().b += k;
  } else {
    norm();
    R.push_back({0, k, 1});
  }
}
static inline void push1(ll k) {
  if (!k) return;
  if (R.empty()) {
    R.push_back({k, 0, 1});
    return;
  }
  single();
  R.back().a += k;
}
// top: b==0 only possible for bottom token (followed by blank)
static inline int rpeek() {
  if (R.empty()) return 0;
  return R.back().a != 0;
}
static inline void rpop1(ll k) {
  single();
  R.back().a -= k;
  if (R.back().a == 0 && R.back().b == 0) R.pop_back();
}
static inline void rpop0() {
  if (R.empty()) return;
  single();
  if (--R.back().b == 0) R.pop_back();
}
void expa(const Seg &x, vector<Seg> &K) {
  if (x.len >= 0) {
    K.push_back(x);
    return;
  }
  for (ll j = 0; j < x.c; j++)
    for (auto &y : pats[-1 - x.len]) expa(y, K);
}
string gstr(ll len) {
  string z = "(";
  for (auto &y : pats[-1 - len])
    z += (y.len < 0 ? gstr(y.len) : to_string(y.len)) + (y.c > 1 ? "^" + to_string(y.c) : "") + " ";
  z.back() = ')';
  return z;
}
string lstr() {
  string s;
  int b;
  ll tot = 0;
  vector<Seg> K;
  for (auto &x : L) expa(x, K);
  vector<Seg> &L = K;
  for (auto &x : L) tot += x.len * x.c;
  s.resize(tot);
  ll p = tot;
  b = top;
  for (int i = L.size() - 1; i >= 0; i--)
    for (ll j = 0; j < L[i].c; j++) {
      for (ll q = 0; q < L[i].len; q++) {
        s[--p] = '0' + b;
        b ^= 1;
      }
      b ^= 1;
    }
  return s;
}
bool halted = false;
unsigned long long H = 0;
inline void hh(int k) { H = (H ^ k) * 1099511628211ULL; }
char st = 'A';
// one macro operation
void op() {
  if (st == 'A') {
    if (rpeek()) {
      hh(1);
      while (R.back().a < 0) explodeR();
      ll a = R.back().a;
      if (R.back().c > 1) single();
      steps += a;
      if (L.empty()) {
        pushbit(1);
        a--;
        rpop1(1);
      }
      if (a) {
        if (top != 1) {
          pushbit(1);
          rpop1(1);
          a--;
        }
        if (a) {
          segpush(1, a);
          rpop1(a);
        }
      }
      return;
    }
    // zero ahead
    if (R.empty()) {
      st = 'B';
      steps += 3;
      R.push_back({2, 0, 1});
      return;
    } // visit
    // R.back().a==0
    if (R.back().b >= 2 || (R.back().b == 1 && R.size() == 1)) {
      if (R.back().b >= 2) {
        R.back().b -= 2;
        if (!R.back().b) R.pop_back();
      } else R.pop_back();
      steps += 3;
      push1(2);
      st = 'B';
      return;
    }
    // single 0 then ones token
    R.pop_back();  // carry; next token a>0
    while (true) { // A>0 [tokens]
      if (R.empty()) {
        st = 'B';
        steps += 3;
        R.push_back({2, 0, 1});
        return;
      }
      Run r = R.back();
      if (r.a < 0) {
        if (!L.empty() && top == 1 && L.back().len == 3) {
          hh(77);
          steps += pA[-1 - r.a] * r.c;
          R.pop_back();
          curpop();
          collapse();
          grouppush(r.a, r.c);
          segpush(3, 1);
        } else {
          hh(78);
          explodeR();
        }
        continue;
      }
      hh(100 + (r.a & 1) * 4 + min(r.b, 3LL) + (r.a == 0) * 50);
      if (r.a == 0) { // 0 0..
        steps += 3;
        if (--R.back().b == 0) R.pop_back();
        push1(2);
        st = 'B';
        return;
      }
      if ((r.a & 1) && r.b == 2) { // digits
        ll n = (r.a - 1) / 2;
        R.pop_back();
        steps += (LL)r.c * (8 * n + 5);
        if (L.empty() || top != 1) { // cell-wise first
          for (ll i = 0; i < r.c; i++) {
            for (ll j = 0; j < n; j++) {
              pushbit(0);
              pushbit(1);
            }
            pushbit(1);
            pushbit(0);
            pushbit(1);
          }
          continue;
        }
        pushalt(2 * n);
        if (r.c > 1) {
          if (L.back().len != 2 * n + 3) collapse();
          segpush(2 * n + 3, r.c - 1);
        }
        segpush(3, 1);
        continue;
      }
      // general single token
      single();
      r = R.back();
      R.pop_back();
      ll q = r.a / 2;
      steps += (LL)8 * q;
      if (q) {
        if (L.empty() || top != 1) {
          for (ll j = 0; j < q; j++) {
            pushbit(0);
            pushbit(1);
          }
        } else pushalt(2 * q);
      }
      if (r.a & 1) { // 0 1 then zeros b (or blank)
        steps += 5;
        pushbit(1);
        pushbit(0);
        pushbit(1);
        if (r.b == 0) { return; }
        if (r.b == 1) { return; }
        if (r.b > 2) {
          R.push_back({0, r.b - 1, 1});
          return;
        }
        continue;
      } else { // A>0 then zeros b
        if (r.b > 0) { R.push_back({0, r.b, 1}); }
        continue;
      }
    }
  } else {
    int r = rpeek();
    if (!L.empty() && L.back().len < 0) {
      Seg g = L.back();
      if (r == 1 && top == 1) {
        hh(79);
        steps += pB[-1 - g.len] * g.c;
        L.pop_back();
        touch();
        rpop1(1);
        if (!R.empty() && R.back().a != 0) norm();
        R.push_back({g.len, 2, g.c});
        norm();
        push1(1);
        return;
      }
      hh(80);
      while (L.back().len < 0) explodeL();
    }
    int x = peek();
    hh(200 + 2 * r + x + (L.empty() ? 0 : 4 * (L.back().len & 1) + 8 * (L.back().len >= 3) + 16 * (L.back().len >= 2)));
    if (x == 1) {
      if (r == 1) { // digits bulk
        Seg s = L.back();
        if ((s.len & 1) && s.len >= 3) { // leave to general if anything odd
          ll n = (s.len - 3) / 2;
          L.pop_back();
          touch();
          top = 1; // seg starts with 1, so previous ends with 1
          steps += (LL)s.c * (2 * n + 5);
          // R: 1.. -> consume r, push 00, ones 2n+2
          rpop1(1);
          // first
          push0(2);
          if (s.c > 1) {
            push1(2 * n + 1);
            norm(); // D_n on top; add c-1 total => c-1 D_n plus last
            R.back().c += s.c - 2;
            norm();
            push0(0);
            push0(0);
            { // add 00
              if (R.back().a == 0) R.pop_back();
              norm();
              R.push_back({0, 2, 1});
            }
          }
          push1(2 * n + 2);
          return;
        }
        popcell();
        steps += 3;
        rpop1(1);
        push0(2);
        return;
      } else { // turn
        popcell();
        steps += 4;
        pushbit(0);
        pushbit(1);
        rpop0();
        st = 'A';
        return;
      }
    }
    // x==0
    if (!L.empty()) {
      Seg s = L.back();
      if (s.len >= 2) {
        ll p = s.len / 2;
        popalt(2 * p);
        steps += 2 * p;
        push1(2 * p);
        return;
      }
    }
    // x=0,y=0
    popcell();
    popcell();
    int z = peek();
    popcell();
    int w = peek();
    if (z == 0) {
      if (w == 1) {
        halted = true;
        return;
      }
      popcell();
      if (!L.empty()) pushbit(0);
      steps += 4;
      push1(3);
      st = 'A';
      return;
    }
    if (w == 0) {
      popcell();
      steps += 4;
      push1(2);
      push0(2);
      return;
    }
    steps += 5;
    pushbit(0);
    push1(2);
    st = 'A';
  }
}

vector<Seg> S1, S2;
int t1 = -1, t2 = -1;
LL st1 = 0, st2 = 0;
unsigned long long H1 = 0;
ll jumps = 0;
size_t lo1 = 0;
bool v1 = false, v2 = false;
const ll MG = 8; // never jump closer than this to a count of zero
void batch(ll &nv) {
  static ll cnt = 0;
  if (cnt++ & 1) return;
  // S1 = state two visits ago, S2 = four visits ago
  size_t m = min(lo_, lo1);
  LL d1 = steps - st1;
  bool ok = v1 && v2 && H == H1 && top == t1 && t1 == t2 && L.size() == S1.size() && S1.size() == S2.size();
  bool any = false;
  ll k = (ll)4e18;
  if (ok)
    for (size_t i = m; i < L.size(); i++) {
      ll dl = L[i].len - S1[i].len, dc = L[i].c - S1[i].c;
      if (dl != S1[i].len - S2[i].len || dc != S1[i].c - S2[i].c || (dl && dc) ||
          (dl && (L[i].len < 0 || S1[i].len < 0 || S2[i].len < 0)) || (dl & 1)) {
        ok = false;
        break;
      }
      if (dl || dc) {
        any = true;
        if (dl < 0 || dc < 0) {
          ll q = dl < 0 ? L[i].len : L[i].c, d = dl < 0 ? -dl : -dc;
          ll kk = (q - MG) / d - 2;
          if (kk < k) k = kk;
        }
      }
    }
  if (ok && any && k >= 1) {
    if (k == (ll)4e18) {
      printf("FOREVER at visit %lld steps %.6g opsj %lld touched from %zu of %zu\n", nv, (double)steps, jumps, m,
             L.size());
      for (size_t i = m ? m - 1 : 0; i < L.size(); i++) {
        printf(" %s^%lld(%+lld,%+lld)", L[i].len < 0 ? gstr(L[i].len).c_str() : to_string(L[i].len).c_str(), L[i].c,
               L[i].len - S1[i].len, L[i].c - S1[i].c);
      }
      printf("\n");
      exit(0);
    }
    LL dd = d1 - (st1 - st2); // second difference
    for (size_t i = m; i < L.size(); i++) {
      L[i].len += k * (L[i].len - S1[i].len);
      L[i].c += k * (L[i].c - S1[i].c);
    }
    steps += (LL)k * d1 + dd * ((LL)k * (k + 1) / 2);
    nv += 2 * k;
    jumps++;
    v1 = v2 = false;
    // renormalise equal neighbours
    vector<Seg> N(L.begin() + m, L.end());
    L.resize(m);
    low(m);
    for (auto &x : N) segpush(x.len, x.c);
    S1 = L;
    S2 = L;
    t1 = top;
    st1 = steps;
    v1 = true;
    H1 = 0;
    lo1 = 0;
    lo_ = L.size() - 1;
    H = 0;
    return;
  }
  // shift: S2<-S1 from lo1, S1<-L from lo_
  size_t a = min(m, min(S1.size(), S2.size()));
  S2.resize(a);
  S2.insert(S2.end(), S1.begin() + a, S1.end());
  size_t b = min(lo_, S1.size());
  b = min(b, L.size());
  S1.resize(b);
  S1.insert(S1.end(), L.begin() + b, L.end());
  t2 = t1;
  t1 = top;
  st2 = st1;
  st1 = steps;
  v2 = v1;
  v1 = true;
  H1 = H;
  H = 0;
  lo1 = lo_;
  lo_ = L.empty() ? 0 : L.size() - 1;
}

void start(char q) {
  st = 'A'; // the first steps up to one of the two forms
  if (q == 'B') st = 'B';
  if (q == 'C') {
    R.push_back({2, 0, 1});
    steps = 3;
  }
  if (q == 'D') {
    R.push_back({1, 0, 1});
    steps = 2;
  }
}
void show() { // the pieces from the right end inwards; . ends in 1, o ends in 0
  int b = top;
  vector<string> t;
  for (int i = L.size() - 1; i >= 0; i--) {
    if (L[i].len < 0) {
      t.push_back(gstr(L[i].len) + "^" + to_string(L[i].c));
      continue;
    }
    t.push_back((b ? "." : "o") + to_string(L[i].len) + (L[i].c > 1 ? "^" + to_string(L[i].c) : ""));
    if ((L[i].len - 1) & 1 && (L[i].c & 1)) b ^= 1;
  }
  int m = t.size();
  printf("  right end: ");
  for (int i = 0; i < min(m, 40); i++) printf("%s ", t[i].c_str());
  printf("\n");
}
// direct simulation, for the check
struct Direct {
  vector<char> t = vector<char>(1 << 20, 0);
  int p = 1 << 19, lo = 1 << 19, s;
  ll n = 0, right = 0;
  void step() {
    static const int W[6][2] = {{1, 1}, {1, 0}, {1, 1}, {1, 0}, {0, 1}, {0, 1}},
                     M[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {-1, -1}, {1, 0}, {-1, 1}},
                     N[6][2] = {{1, 0}, {2, 3}, {3, 1}, {4, 5}, {0, -1}, {1, 4}};
    int x = t[p];
    if (s == 4 && x) {
      puts("direct run halts");
      exit(1);
    }
    t[p] = W[s][x];
    int m = M[s][x];
    s = N[s][x];
    if (m > 0) right -= t[p + 1];
    else right += t[p];
    p += m;
    if (p < lo) lo = p;
    n++;
  }
  string tape() {
    int a = lo;
    while (a < p && !t[a]) a++;
    string o;
    for (; a < p; a++) o += char('0' + t[a]);
    return o;
  }
};
int check(ll T, char q) {
  Direct d;
  d.s = q - 'A';
  start(q);
  ll n = 0;
  bool any = false;
  while (steps < T && !halted) {
    if (R.empty() && st == 'A' && steps > 0) {
      while (d.n < (ll)steps) d.step();
      string a = lstr();
      a.erase(0, min(a.find('1'), a.size()));
      if (d.s || d.right || d.t[d.p] || d.tape() != a) {
        printf("differs at step %lld\n", (ll)steps);
        return 1;
      }
      n++;
      if (any) batch(n);
      else { any = true; }
    }
    op();
  }
  printf("equal at all %lld stops looked at, up to step %lld (%lld batch jumps)\n", n, (ll)steps, jumps);
  return 0;
}
int main(int c, char **v) {
  if (c < 4) {
    puts("usage: segments run|check STATE STEPS [PRINTFACTOR]");
    return 1;
  }
  char q = v[2][0];
  LL T = (LL)atof(v[3]);
  double f = c > 4 ? atof(v[4]) : 10;
  if (string(v[1]) == "check") return check((ll)T, q);
  start(q);
  ll nv = 0;
  LL next = 1000;
  while (!halted && steps < T) {
    if (R.empty() && st == 'A') {
      nv++;
      batch(nv);
      if (steps >= next) {
        ll cells = 0;
        for (auto &x : L) cells += x.len < 0 ? (ll)pC[-1 - x.len] * x.c : x.len * x.c;
        printf("steps %.5g, stops %lld, tape %lld cells in %zu items, %lld jumps\n", (double)steps, nv, cells, L.size(),
               jumps);
        show();
        fflush(stdout);
        next = (LL)((double)steps * f);
      }
    }
    op();
  }
  printf("%s after %.6g steps\n", halted ? "HALT" : "no halt", (double)steps);
}
