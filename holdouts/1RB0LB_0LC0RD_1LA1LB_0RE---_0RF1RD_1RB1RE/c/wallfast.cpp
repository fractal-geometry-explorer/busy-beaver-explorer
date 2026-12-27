// Event-by-event simulator of the separator lists (rules: py/separators.py) of the table 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE.
// The same rules as wallev.cpp, about five times faster on long runs: gaps sit in chunks of up to 256, so a bounce changes one number a chunk.
// build: clang++ -O3 -march=native -DW=250 -o wallfast wallfast.cpp    (W = most 64-bit words per integer; stops when they are used up)
// usage: wallfast EVENTS "BOUNCE TOKENS" [CHECKFILE]; starts "1 .0 1" (1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE), "1 .0 1 .00 1" (the table above)
// "@FILE" instead of a start continues from a saved state (state.bin, or state.gz of wallev).  "UNKNOWN wall 1" is a halt. Checkpoints go to $LR_CKPT if set (longrun).
#include <bits/stdc++.h>
using namespace std;
#ifndef W
#define W 4
#endif
#ifndef CKS
#define CKS 900  // seconds between checkpoints
#endif
// Integers: a machine word while |x| < 2^62, otherwise n limbs in two's complement (at most W), from free lists by size.
struct Big {
  int n, k;
  uint64_t a[1];
};
static vector<Big*> pool[12];
static const long long LIM = 1ll << 62;
static bool full = false;
static Big* get(int n) {
  int k = 1;
  while ((2 << k) < n) k++;
  if (pool[k].empty()) {
    size_t z = (sizeof(Big) + 8 * (2 << k) + 15) / 16 * 16;
    char* b = (char*)malloc(z * 64);
    for (int i = 0; i < 64; i++) {
      Big* q = (Big*)(b + z * i);
      q->k = k;
      pool[k].push_back(q);
    }
  }
  Big* b = pool[k].back();
  pool[k].pop_back();
  b->n = n;
  return b;
}
static inline void put(Big* b) { pool[b->k].push_back(b); }
static inline Big* copy(const Big* o) {
  Big* b = get(o->n);
  memcpy(b->a, o->a, 8 * o->n);
  return b;
}
struct I {
  long long s;
  Big* p;
  I(long long x = 0) : s(x), p(nullptr) {}
  I(const I& o) : s(o.s), p(o.p ? copy(o.p) : nullptr) {}
  I(I&& o) noexcept : s(o.s), p(o.p) { o.p = nullptr; }
  ~I() {
    if (p) put(p);
  }
  I& operator=(const I& o) {
    if (this == &o) return *this;
    s = o.s;
    if (o.p) {
      if (p && (2 << p->k) >= o.p->n) {
        p->n = o.p->n;
        memcpy(p->a, o.p->a, 8 * o.p->n);
      } else {
        if (p) put(p);
        p = copy(o.p);
      }
    } else if (p) {
      put(p);
      p = nullptr;
    }
    return *this;
  }
  I& operator=(I&& o) noexcept {
    swap(s, o.s);
    swap(p, o.p);
    return *this;
  }
  void norm() {
    int n = p->n;
    uint64_t* a = p->a;
    while (n > 1 && a[n - 1] == (uint64_t)((int64_t)a[n - 2] >> 63)) n--;
    p->n = n;
    if (n == 1) {
      long long v = (long long)a[0];
      if (v < LIM && v > -LIM) {
        s = v;
        put(p);
        p = nullptr;
      }
    }
  }
  I& add(const I& o, bool sub) {
    if (!p && !o.p) {
      long long r = sub ? s - o.s : s + o.s;
      if (r < LIM && r > -LIM) {
        s = r;
        return *this;
      }
    }
    if (!o.p && !o.s) return *this;
    if (p) {  // in place, stopping when the carry dies: the usual case of a short number added to a long one
      const uint64_t so = o.s, *y = o.p ? o.p->a : &so;
      int ny = o.p ? o.p->n : 1, nx = p->n;
      uint64_t* x = p->a;
      if (ny < nx) {
        unsigned long long cy = sub;
        uint64_t mm = sub ? ~0ull : 0, fy = ((int64_t)y[ny - 1] >> 63) ^ mm;
        int i = 0;
        for (; i < ny; i++) x[i] = __builtin_addcll(x[i], y[i] ^ mm, cy, &cy);
        uint64_t old = x[nx - 1];
        for (; i < nx - 1 && cy != (fy & 1); i++) x[i] = __builtin_addcll(x[i], fy, cy, &cy);
        if (cy == (fy & 1)) {
          if (x[nx - 1] + 1 < 2) norm();
          return *this;
        }  // carry 1 with ff.. or 0 with 0: the rest does not change
        uint64_t top = __builtin_addcll(old, fy, cy, &cy);
        if ((int64_t)(old ^ top) >= 0) {
          x[nx - 1] = top;
          if (top == 0 || top == ~0ull) norm();
          return *this;
        }
        x[nx - 1] = top;
        int kk = nx + 1;
        if ((2 << p->k) < kk) {
          Big* r = get(kk);
          memcpy(r->a, x, 8 * nx);
          put(p);
          p = r;
        }
        p->a[nx] = (int64_t)old < 0 && top >> 62 ? ~0ull : 0;
        p->n = kk;
        norm();
        if (p && p->n > W) full = true;
        return *this;
      }
    }
    uint64_t sa = s, sb = o.s;
    const uint64_t *a = p ? p->a : &sa, *b = o.p ? o.p->a : &sb;
    int na = p ? p->n : 1, nb = o.p ? o.p->n : 1, n = max(na, nb) + 1;
    Big* r = p && (2 << p->k) >= n ? p : get(n);
    uint64_t fa = (int64_t)a[na - 1] >> 63, fb = (int64_t)b[nb - 1] >> 63, m = sub ? ~0ull : 0;
    unsigned long long c = sub;
    int q = min(na, nb);
    for (int i = 0; i < q; i++) r->a[i] = __builtin_addcll(a[i], b[i] ^ m, c, &c);
    for (int i = q; i < n; i++) r->a[i] = __builtin_addcll(i < na ? a[i] : fa, (i < nb ? b[i] : fb) ^ m, c, &c);
    if (r != p) {
      if (p) put(p);
      p = r;
    }
    p->n = n;
    norm();
    if (p && p->n > W) full = true;
    return *this;
  }
  I& operator+=(const I& o) { return add(o, false); }
  I& operator-=(const I& o) { return add(o, true); }
  bool neg() const { return p ? p->a[p->n - 1] >> 63 : s < 0; }
  bool zero() const { return !p && !s; }
  void half() {
    if (!p) {
      s >>= 1;
      return;
    }
    uint64_t* a = p->a;
    int n = p->n;
    for (int i = 0; i < n; i++) a[i] = (a[i] >> 1) | (i + 1 < n ? a[i + 1] << 63 : (a[i] & (1ull << 63)));
    norm();
  }
  bool odd() const { return (p ? p->a[0] : (uint64_t)s) & 1; }
  uint64_t limb(int i) const {
    return p ? (i < p->n ? p->a[i] : (uint64_t)((int64_t)p->a[p->n - 1] >> 63)) : i ? (s < 0 ? ~0ull : 0) : (uint64_t)s;
  }
};
static inline I operator+(I x, const I& y) {
  x += y;
  return x;
}
static inline I operator-(I x, const I& y) {
  x -= y;
  return x;
}
static inline bool operator<(const I& x, const I& y) {
  if (!x.p && !y.p) return x.s < y.s;
  bool u = x.neg(), v = y.neg();
  if (u != v) return u;
  if (!x.p) return !v;
  if (!y.p) return u;
  if (x.p->n != y.p->n) return (x.p->n < y.p->n) != u;
  for (int i = x.p->n - 1; i >= 0; i--)
    if (x.p->a[i] != y.p->a[i]) return x.p->a[i] < y.p->a[i];
  return false;
}
static long double ld(const I& x) {
  long double r = 0;
  for (int i = x.p ? x.p->n - 1 : 0; i >= 0; i--) r = r * 18446744073709551616.0L + x.limb(i);
  return r;
}
struct Raw {
  uint64_t a[W + 2];
};
static Raw raw(const I& x) {
  Raw r;
  for (int i = 0; i < W + 2; i++) r.a[i] = x.limb(i);
  return r;
}
static I cook(const Raw& r) {
  I x;
  x.p = get(W + 2);
  for (int i = 0; i < W + 2; i++) x.p->a[i] = r.a[i];
  x.norm();
  return x;
}
static string str(const I& y) {
  if (y.neg()) return "-" + str(I(0) - y);
  if (!y.p) return to_string(y.s);
  Raw x = raw(y);
  string r;
  int t = W - 1;
  while (t >= 0) {
    while (t >= 0 && !x.a[t]) t--;
    if (t < 0) break;
    unsigned __int128 c = 0;
    for (int i = t; i >= 0; i--) {
      c = (c << 64) | x.a[i];
      x.a[i] = (uint64_t)(c / 1000000000000000000ull);
      c %= 1000000000000000000ull;
    }
    while (t >= 0 && !x.a[t]) t--;
    string q = to_string((uint64_t)c);
    if (t >= 0) q = string(18 - q.size(), '0') + q;
    reverse(q.begin(), q.end());
    r += q;
  }
  reverse(r.begin(), r.end());
  return r;
}
static string hex(const I& y) {
  if (y.neg()) return "-" + hex(I(0) - y);
  char b[20];
  if (!y.p) {
    snprintf(b, 20, "x%llx", y.s);
    return b;
  }
  string r = "x";
  bool on = false;
  for (int i = y.p->n - 1; i >= 0; i--)
    if (on || y.p->a[i] || !i) {
      snprintf(b, 20, on ? "%016llx" : "%llx", (unsigned long long)y.p->a[i]);
      on = true;
      r += b;
    }
  return r;
}
static I parse(const string& s) {
  Raw r;
  memset(&r, 0, sizeof r);
  if (s[0] == 'x') {
    int n = s.size();
    for (int k = 0; k < n - 1; k++) {
      char c = s[n - 1 - k];
      r.a[k / 16] |= (uint64_t)(c <= '9' ? c - '0' : c - 'a' + 10) << (4 * (k % 16));
    }
  } else
    for (char c : s) {
      unsigned __int128 q = c - '0';
      for (int i = 0; i < W; i++) {
        q += (unsigned __int128)r.a[i] * 10;
        r.a[i] = (uint64_t)q;
        q >>= 64;
      }
    }
  return cook(r);
}
static I INF;
// A stretch of gaps is a treap of chunks.  Slot j of a chunk holds c[j]; the gap is c[j] + off for even j, c[j] - off for odd j, so a
// bounce (even positions grow, odd ones shrink) only changes off; lz is the same for the two subtrees (even positions of each: + lz).
static const int CP = 256;
static inline uint64_t keyof(const I& x) {
  int nb;
  uint64_t t;
  if (!x.p) {
    if (x.s <= 0) return 0;
    nb = 64 - __builtin_clzll(x.s);
    t = (uint64_t)x.s << (64 - nb);
  } else {
    int n = x.p->n;
    const uint64_t* a = x.p->a;
    if ((int64_t)a[n - 1] < 0) return 0;
    if (!a[n - 1]) n--;
    int z = __builtin_clzll(a[n - 1]);
    nb = 64 * n - z;
    t = a[n - 1] << z;
    if (z) t |= a[n - 2] >> (64 - z);
  }
  return ((uint64_t)nb << 46) | (t >> 18);
}  // monotone in x >= 0
struct N {
  int l, r, sz, h, t;
  uint32_t p;
  int m[2];
  bool ok;
  I off, lz, mn[2];
  uint64_t key[CP];
  I c[CP];
};
static vector<N*> P;
static vector<int> fr;
static uint64_t rs = 88172645463325252ull;
static uint32_t rnd() {
  rs ^= rs << 13;
  rs ^= rs >> 7;
  rs ^= rs << 17;
  return rs >> 32;
}
static inline int SZ(int i) { return i ? P[i]->sz : 0; }
static int nw() {
  int i;
  if (fr.size()) {
    i = fr.back();
    fr.pop_back();
  } else {
    i = P.size();
    P.push_back(new N);
  }
  N& n = *P[i];
  n.l = n.r = n.sz = 0;
  n.h = n.t = CP / 2;
  n.p = rnd();
  n.ok = false;
  n.off = I(0);
  n.lz = I(0);
  return i;
}
static inline void setc(N& n, int j, I&& v) {
  if (j & 1)
    v += n.off;
  else
    v -= n.off;
  n.key[j] = keyof(v);
  n.c[j] = std::move(v);
}
static inline I val(const N& n, int j) {
  I v = n.c[j];
  if (j & 1)
    v -= n.off;
  else
    v += n.off;
  return v;
}
static void own(N& n) {
  if (n.ok) return;
  for (int q = 0; q < 2; q++) {
    int b = -1;
    for (int j = n.h + ((n.h ^ q) & 1); j < n.t; j += 2)
      if (b < 0 || n.key[j] < n.key[b] || (n.key[j] == n.key[b] && !(n.c[b] < n.c[j]))) b = j;
    n.m[q] = b;
  }
  n.ok = true;
}  // rightmost of the least, by slot parity
static int mk(I v) {
  int i = nw();
  N& n = *P[i];
  n.t = n.h + 1;
  n.sz = 1;
  setc(n, n.h, std::move(v));
  return i;
}
static inline int first(const N& n) { return SZ(n.l); }  // position of slot h in the subtree
static void app(int i, const I& d, bool neg) {
  if (!i) return;
  N& n = *P[i];
  bool f = ((SZ(n.l) ^ n.h) & 1) ^ neg;
  if (f)
    n.off -= d;
  else
    n.off += d;
  if (n.l || n.r) {
    if (neg) {
      n.lz -= d;
      n.mn[0] -= d;
      if (n.sz > 1) n.mn[1] += d;
    } else {
      n.lz += d;
      n.mn[0] += d;
      if (n.sz > 1) n.mn[1] -= d;
    }
  }
}
static void push(int i) {
  N& n = *P[i];
  if (n.lz.zero()) return;
  app(n.l, n.lz, false);
  app(n.r, n.lz, (SZ(n.l) + n.t - n.h) & 1);
  n.lz = I(0);
}
static I least(int i, int q) {
  N& n = *P[i];
  if (n.l || n.r) return n.mn[q];
  own(n);
  int j = n.m[(q ^ n.h) & 1];
  return j < 0 ? INF : val(n, j);
}
static void pull(int i) {
  N& n = *P[i];
  int o = n.t - n.h, ls = SZ(n.l);
  n.sz = ls + SZ(n.r) + o;
  if (!n.l && !n.r) return;
  own(n);
  for (int q = 0; q < 2; q++) {
    I b = INF;
    int j = n.m[(q ^ ls ^ n.h) & 1];
    if (j >= 0) b = val(n, j);
    if (n.l) {
      I x = least(n.l, q);
      if (x < b) b = std::move(x);
    }
    if (n.r) {
      I x = least(n.r, (q ^ ls ^ o) & 1);
      if (x < b) b = std::move(x);
    }
    n.mn[q] = std::move(b);
  }
}
static void del(int i) { fr.push_back(i); }
static int mgT(int a, int b) {
  if (!a) return b;
  if (!b) return a;
  if (P[a]->p > P[b]->p) {
    push(a);
    int x = mgT(P[a]->r, b);
    P[a]->r = x;
    pull(a);
    return a;
  }
  push(b);
  int x = mgT(a, P[b]->l);
  P[b]->l = x;
  pull(b);
  return b;
}
static void sp(int t, int k, int& a, int& b) {
  if (!t) {
    a = b = 0;
    return;
  }
  if (k <= 0) {
    a = 0;
    b = t;
    return;
  }
  if (k >= SZ(t)) {
    a = t;
    b = 0;
    return;
  }
  push(t);
  N& n = *P[t];
  int ls = SZ(n.l), o = n.t - n.h;
  if (k <= ls) {
    int x;
    sp(n.l, k, a, x);
    n.l = x;
    pull(t);
    b = t;
  } else if (k >= ls + o) {
    int x;
    sp(n.r, k - ls - o, x, b);
    n.r = x;
    pull(t);
    a = t;
  } else {
    int u = nw();
    N& m = *P[u];
    int cut = n.h + k - ls;
    m.p = n.p;
    m.off = n.off;
    m.lz = I(0);  // the smaller half moves
    if (cut - n.h < n.t - cut) {
      m.h = n.h;
      m.t = cut;
      for (int j = m.h; j < cut; j++) {
        m.key[j] = n.key[j];
        m.c[j] = std::move(n.c[j]);
      }
      n.h = cut;
      m.l = n.l;
      m.r = 0;
      n.l = 0;
      a = u;
      b = t;
    } else {
      m.h = cut;
      m.t = n.t;
      for (int j = cut; j < n.t; j++) {
        m.key[j] = n.key[j];
        m.c[j] = std::move(n.c[j]);
      }
      n.t = cut;
      m.r = n.r;
      m.l = 0;
      n.r = 0;
      a = t;
      b = u;
    }
    n.ok = m.ok = false;
    pull(t);
    pull(u);
  }
}
static void room(N& n, int f, int b) {
  if (n.h >= f && n.t + b <= CP) return;
  int o = n.t - n.h, h = (CP - o - f - b) / 2 + f;
  if ((h ^ n.h) & 1) h += h > f ? -1 : 1;  // move by an even number of slots
  if (h < n.h)
    for (int j = 0; j < o; j++) {
      n.c[h + j] = std::move(n.c[n.h + j]);
      n.key[h + j] = n.key[n.h + j];
    }
  else
    for (int j = o; j-- > 0;) {
      n.c[h + j] = std::move(n.c[n.h + j]);
      n.key[h + j] = n.key[n.h + j];
    }
  n.ok = false;
  n.h = h;
  n.t = h + o;
}
static void pre(int t, int a) {
  N& n = *P[t];
  push(t);
  if (n.l) {
    pre(n.l, a);
    pull(t);
    return;
  }
  N& m = *P[a];
  int o = m.t - m.h;
  room(n, o, 0);
  for (int j = 0; j < o; j++) setc(n, n.h - o + j, val(m, m.h + j));
  n.h -= o;
  n.ok = false;
  pull(t);
}
static void post(int t, int a) {
  N& n = *P[t];
  push(t);
  if (n.r) {
    post(n.r, a);
    pull(t);
    return;
  }
  N& m = *P[a];
  int o = m.t - m.h;
  room(n, 0, o);
  for (int j = 0; j < o; j++) setc(n, n.t + j, val(m, m.h + j));
  n.t += o;
  n.ok = false;
  pull(t);
}
static int mg(int a, int b) {
  if (!a) return b;
  if (!b) return a;
  const int FULL = CP - 2;
  bool sa = !P[a]->l && !P[a]->r, sb = !P[b]->l && !P[b]->r;
  if (sa && (!sb || P[a]->sz <= P[b]->sz)) {
    int q = b;
    while (P[q]->l) q = P[q]->l;
    if (P[q]->t - P[q]->h + P[a]->sz <= FULL) {
      pre(b, a);
      del(a);
      return b;
    }
  } else if (sb) {
    int q = a;
    while (P[q]->r) q = P[q]->r;
    if (P[q]->t - P[q]->h + P[b]->sz <= FULL) {
      post(a, b);
      del(b);
      return a;
    }
  }
  return mgT(a, b);
}
static void bump(int t, const I& d) {
  N& n = *P[t];
  push(t);
  if (n.l)
    bump(n.l, d);
  else {
    n.c[n.h] += d;
    n.key[n.h] = keyof(n.c[n.h]);
    if (n.ok && n.m[n.h & 1] == n.h) n.ok = false;
  }
  pull(t);
}  // add d to the first gap
static void pushfront(int& t, I v) {
  if (!t) {
    t = mk(std::move(v));
    return;
  }
  N& n = *P[t];
  if (!n.l && !n.r && n.t - n.h <= CP - 3) {
    room(n, 1, 0);
    n.h--;
    setc(n, n.h, std::move(v));
    n.sz++;
    n.ok = false;
    return;
  }
  t = mg(mk(std::move(v)), t);
}
static void pushback(int& t, I v) {
  if (!t) {
    t = mk(std::move(v));
    return;
  }
  N& n = *P[t];
  if (!n.l && !n.r && n.t - n.h <= CP - 3) {
    room(n, 0, 1);
    setc(n, n.t, std::move(v));
    n.t++;
    n.sz++;
    n.ok = false;
    return;
  }
  t = mg(t, mk(std::move(v)));
}
static I popfront(int& t) {
  N& n = *P[t];
  if (!n.l && !n.r) {
    I v = val(n, n.h);
    n.h++;
    n.sz--;
    n.ok = false;
    if (!n.sz) {
      del(t);
      t = 0;
    }
    return v;
  }
  int a, b;
  sp(t, 1, a, b);
  I v = val(*P[a], P[a]->h);
  del(a);
  t = b;
  return v;
}
static I popback(int& t) {
  N& n = *P[t];
  if (!n.l && !n.r) {
    I v = val(n, n.t - 1);
    n.t--;
    n.sz--;
    n.ok = false;
    if (!n.sz) {
      del(t);
      t = 0;
    }
    return v;
  }
  int a, b;
  sp(t, P[t]->sz - 1, a, b);
  I v = val(*P[b], P[b]->h);
  del(b);
  t = a;
  return v;
}
// index of the last zero among odd positions, or -1
static int lastzero(int t) {
  int off = 0, par = 1;
  if (SZ(t) < 2 || !least(t, 1).zero()) return -1;
  while (t) {
    push(t);
    N& n = *P[t];
    int ls = SZ(n.l), o = n.t - n.h;
    int pr = (par + ls + o) & 1;
    if (n.r && (pr == 0 || SZ(n.r) > 1) && least(n.r, pr).zero()) {
      off += ls + o;
      t = n.r;
      par = pr;
      continue;
    }
    own(n);
    int j = n.m[(par ^ ls ^ n.h) & 1];
    if (j >= 0 && val(n, j).zero()) return off + ls + j - n.h;
    t = n.l;
  }
  abort();
}
static void out(int t, vector<I>& o) {
  if (!t) return;
  push(t);
  N& n = *P[t];
  out(n.l, o);
  for (int j = n.h; j < n.t; j++) o.push_back(val(n, j));
  out(n.r, o);
}
struct F {
  string w;
  I g;
  int t;
};  // a wall, the first gap right of it, the other gaps up to the next wall
static vector<F> st;
static int A = 0;
static I gs, nb;
static unsigned long long ev = 0;
static map<string, unsigned long long> cnt;
static bool HX = false;
static string S_(const I& x) { return HX ? hex(x) : str(x); }
static string dump(size_t lim = 1e9) {
  vector<I> o;
  out(A, o);
  o.push_back(gs);
  string r = ".";
  r += "0";
  for (size_t i = 0; i < o.size(); i++) {
    if (i) r += " .0";
    r += " " + S_(o[i]);
  }
  for (size_t j = st.size(); j-- > 0 && lim; lim--) {
    r += " ." + st[j].w + " " + S_(st[j].g);
    vector<I> q;
    out(st[j].t, q);
    for (auto& x : q) r += " .0 " + S_(x);
  }
  return r;
}
static string ck;
static void wr(const string& n, const string& x) {
  string p = ck + "/" + n;
  FILE* f = fopen((p + ".tmp").c_str(), "w");
  fwrite(x.data(), 1, x.size(), f);
  fclose(f);
  rename((p + ".tmp").c_str(), p.c_str());
}
static string prog() {
  char b[200];
  snprintf(b, 200, "events %.4e sweeps 10^%.2f walls %zu", (double)ev, (double)(log10l(ld(nb))), st.size());
  string r = b;
  for (auto& e : cnt) r += "; " + e.first + ": " + to_string(e.second);
  return r;
}
// state.bin: a line "WALLS1 events sweeps walls counts..", then the stretches from the far end to the head: wall, number of gaps, gaps
// (two bytes for the length, then that many bytes, two's complement); frozen stretches keep their bytes from one save to the next
static void wg(FILE* f, const I& x) {
  static uint8_t b[8 * W + 32];
  int n = x.p ? x.p->n : 1;
  for (int i = 0; i < n; i++) {
    uint64_t l = x.limb(i);
    memcpy(b + 8 * i, &l, 8);
  }
  n *= 8;
  uint8_t sg = b[n - 1] & 0x80 ? 0xff : 0;
  while (n > 1 && b[n - 1] == sg && ((b[n - 2] ^ sg) & 0x80) == 0) n--;
  uint16_t h = n;
  fwrite(&h, 2, 1, f);
  fwrite(b, 1, n, f);
}
static I rg(FILE* f) {
  uint16_t h;
  if (fread(&h, 2, 1, f) != 1 || h > 8 * W) {
    fprintf(stderr, "bad state.bin\n");
    exit(2);
  }
  Raw r;
  if (fread(r.a, 1, h, f) != h) {
    fprintf(stderr, "short state.bin\n");
    exit(2);
  }
  uint8_t* b = (uint8_t*)r.a;
  memset(b + h, b[h - 1] & 0x80 ? 0xff : 0, sizeof r.a - h);
  return cook(r);
}
static void ws_(FILE* f, int t) {
  if (!t) return;
  push(t);
  N& n = *P[t];
  ws_(f, n.l);
  for (int j = n.h; j < n.t; j++) wg(f, val(n, j));
  ws_(f, n.r);
}
static void save() {
  wr("PROGRESS", prog());
  string p = ck + "/state.bin";
  FILE* f = fopen((p + ".tmp").c_str(), "w");
  if (!f) {
    fprintf(stderr, "checkpoint failed\n");
    return;
  }
  fprintf(f, "WALLS1 %llu %s %zu", ev, hex(nb).c_str(), st.size());
  for (auto& e : cnt) {
    string k = e.first;
    for (char& q : k)
      if (q == ' ') q = '_';
    fprintf(f, " %s=%llu", k.c_str(), e.second);
  }
  fputc('\n', f);
  for (auto& e : st) {
    fprintf(f, ".%s %d\n", e.w.c_str(), SZ(e.t) + 1);
    wg(f, e.g);
    ws_(f, e.t);
  }
  fprintf(f, ". %d\n", SZ(A) + 1);
  ws_(f, A);
  wg(f, gs);
  bool ok = !ferror(f) && fflush(f) == 0;
  fclose(f);
  if (ok)
    rename((p + ".tmp").c_str(), p.c_str());
  else
    fprintf(stderr, "checkpoint failed\n");
}
static bool load(const string& fn) {
  FILE* f = fopen(fn.c_str(), "r");
  if (!f) return false;
  char* l = 0;
  size_t z = 0;
  if (getline(&l, &z, f) < 0 || strncmp(l, "WALLS1 ", 7)) {
    fclose(f);
    return false;
  }
  istringstream q(l + 7);
  string x;
  size_t nw;
  q >> ev >> x >> nw;
  nb = parse(x);
  while (q >> x) {
    size_t p = x.rfind('=');
    string k = x.substr(0, p);
    for (char& ch : k)
      if (ch == '_') ch = ' ';
    cnt[k] = stoull(x.substr(p + 1));
  }
  for (size_t i = 0; i <= nw; i++) {
    if (getline(&l, &z, f) < 0) {
      fprintf(stderr, "short state.bin\n");
      exit(2);
    }
    char* sp = strchr(l, ' ');
    int m = atoi(sp + 1);
    F e;
    e.w = string(l + 1, sp);
    e.t = 0;
    if (i < nw) {
      e.g = rg(f);
      for (int k = 1; k < m; k++) pushback(e.t, rg(f));
      st.push_back(std::move(e));
    } else {
      for (int k = 1; k < m; k++) pushback(A, rg(f));
      gs = rg(f);
    }
  }
  free(l);
  if (fgetc(f) != EOF) {
    fprintf(stderr, "state.bin too long\n");
    exit(2);
  }
  fclose(f);
  fprintf(stderr, "resumed at event %llu\n", ev);
  return true;
}
int main(int c, char** v) {  // ev EVENTS "START" [CHKFILE]    START: bounce, then tokens
  {
    Raw q;
    memset(&q, 0, sizeof q);
    q.a[W - 1] = 1ull << 62;
    INF = cook(q);
  }
  P.push_back(nullptr);
  unsigned long long NE = strtod(v[1], 0);
  string start = v[2];
  bool have = false;
  if (getenv("LR_CKPT")) {
    ck = getenv("LR_CKPT");
    have = load(ck + "/state.bin");
  }
  if (!have && start[0] == '@') have = load(start.substr(1));
  if (!have && (getenv("LR_CKPT") || start[0] == '@')) {
    if (getenv("LR_CKPT")) ck = getenv("LR_CKPT");
    string fn = ck + "/state.gz";
    if (!ifstream(fn) && start[0] == '@') fn = start.substr(1);
    stringstream f;
    if (ifstream(fn)) {
      FILE* q = popen(("gzip -dc " + fn).c_str(), "r");
      string t;
      static char b[1 << 16];
      size_t n;
      while ((n = fread(b, 1, sizeof b, q)) > 0) t.append(b, n);
      if (pclose(q)) {
        fprintf(stderr, "bad state file\n");
        return 2;
      }
      f.str(t);
    } else if (start[0] == '@') {
      fprintf(stderr, "no state file\n");
      return 2;
    }
    string l;
    if (getline(f, l)) {
      size_t p = l.find(' ');
      ev = stoull(l.substr(0, p));
      start = l.substr(p + 1);
      while (getline(f, l)) {
        p = l.find('=');
        cnt[l.substr(0, p)] = stoull(l.substr(p + 1));
      }
      fprintf(stderr, "resumed at event %llu\n", ev);
    }
  }
  time_t lastck = time(0);
  if (!have) {
    istringstream f(start);
    string x;
    f >> x;
    nb = parse(x);
    f >> x;
    vector<I> cur;
    string wall = "";
    vector<F> fs;
    bool first = true;
    vector<vector<I>> g(1);
    vector<string> ws;
    while (f >> x) {
      if (x[0] == '.') {
        if (x != ".0") {
          ws.push_back(x.substr(1));
          g.emplace_back();
        }
      } else
        g.back().push_back(parse(x));
    }
    for (size_t j = 0; j < g[0].size(); j++) pushback(A, g[0][j]);
    gs = popback(A);
    for (size_t j = ws.size(); j-- > 0;) {
      F e;
      e.w = ws[j];
      e.g = g[j + 1][0];
      e.t = 0;
      for (size_t q = 1; q < g[j + 1].size(); q++) pushback(e.t, g[j + 1][q]);
      st.push_back(e);
    }
  }
  map<string, string> chk;
  if (c > 3) {
    ifstream f(v[3]);
    string l;
    while (getline(f, l)) {
      auto p = l.find(':');
      istringstream s(l);
      string a, b;
      s >> a >> b;
      chk[b] = l.substr(p + 2);
    }
  }
  unsigned long long okc = 0;
  time_t t0 = time(0), tl = t0;
  I one(1);
  I nextchk;
  vector<I> cl;
  for (auto& e : chk) cl.push_back(parse(e.first));
  sort(cl.begin(), cl.end());
  size_t ci = 0;
  while (ci < cl.size() && !(nb < cl[ci])) ci++;
  for (; ev < NE; ev++) {
    if (ck.size() && !(ev & 0xffff) && time(0) - lastck >= CKS) {
      save();
      lastck = time(0);
    }
    if ((nb.neg()) || full || (nb.p && nb.p->n >= W)) {
      printf("integer range used up\n");
      break;
    }
    // number of separators = size of A (gaps g0..g_{s-1}); make it odd
    if (!(SZ(A) & 1)) {
      if (A) {
        bump(A, one);
        pushfront(A, I(-1));
      } else {
        gs += one;
        A = mk(I(-1));
      }
    }
    bool wl = st.size();
    bool std = wl && (st.back().w == "00" || st.back().w == "01");
    I k(1);
    if (std) {
      F& f = st.back();
      bool p1 = f.w == "01";
      k = INF;
      if (SZ(A) > 1) k = least(A, 1);
      I a = gs + gs;
      if (!p1) a -= one;
      if (a < k) k = a;
      I b = f.g + f.g;
      if (p1) b -= one;
      if (b < k) k = b;
    }
    if (ci < cl.size() && cl[ci] < nb + k) k = cl[ci] - nb;
    // k bounces: even gaps +k, odd gaps -k, g0 another k
    app(A, k, false);
    bump(A, k);
    gs -= k;
    nb += k;
    bool appended = false;
    if (!wl) {  // the right end: a new separator and a gap of 1
      if (gs.zero()) {
        F e;
        e.w = "00";
        e.g = one;
        e.t = 0;
        st.push_back(e);
        gs = popback(A);
      }  // gap gone: its two separators are a wall
      else {
        pushback(A, gs);
        gs = one;
      }
    } else if (std) {
      F& f = st.back();
      bool p1 = f.w == "01";
      I m = k;
      if (p1) m += one;
      m.half();
      gs += m;
      f.g -= m;
      if (k.odd()) f.w = p1 ? "00" : "01";
    } else {
      F& f = st.back();
      string w = f.w;
      if (w == "001")
        f.w = "011";
      else if (w == "011") {
        f.w = "0";
        gs += one;
      } else if (w == "000") {
        f.w = "0";
        f.g += one;
      } else if (w.substr(0, 3) == "000") {
        cnt["wall " + w]++;
        if (w.find('1') != string::npos && w != "00001") {
          printf("DANGER %s before bounce %s event %llu\n", w.c_str(), str(nb).c_str(), ev);
        }
        // the gap gs may be 0 now: merge below; the new block of length 1
        if (gs.zero()) {
          F e;
          e.w = "00";
          e.g = one;
          e.t = 0;
          f.w = w.substr(3);
          st.push_back(e);
          gs = popback(A);
          goto zeros;
        }
        pushback(A, gs);
        gs = one;
        f.w = w.substr(3);
      } else {
        printf("UNKNOWN wall %s at bounce %s event %llu\nSTATE %s %s\n", w.c_str(), str(nb).c_str(), ev, str(nb).c_str(),
               dump().c_str());
        break;
      }
    }
  zeros:
    if (st.size() && wl) {
      if (gs.zero()) {
        st.back().w = "0" + st.back().w;
        gs = popback(A);
      }
      if (st.back().g.zero()) {
        F& f = st.back();
        if (f.t) {
          f.w += "0";
          f.g = popfront(f.t);
        } else if (st.size() > 1) {
          F e = st[st.size() - 2];
          cnt["meets " + f.w + " + " + e.w]++;
          e.w = f.w + e.w;
          st.pop_back();
          st.back() = e;
        } else {
          st.pop_back();
        }
      }
    }
    while (true) {
      int z = lastzero(A);
      if (z < 0) break;
      int a, b, d, e;
      sp(A, z, a, b);
      d = b;
      popfront(d);
      e = d;
      F f;
      f.w = "00";
      A = a;
      if (!e) {
        f.g = gs;
        f.t = 0;
      } else {
        f.g = popfront(e);
        pushback(e, gs);
        f.t = e;
      }
      gs = popback(A);
      st.push_back(f);
    }
    // a resolved wall opens the next stretch
    while (st.size() && st.back().w == "0") {
      F f = st.back();
      st.pop_back();
      pushback(A, gs);
      if (f.t) {
        gs = popback(f.t);
        pushback(A, f.g);
        A = mg(A, f.t);
      } else
        gs = f.g;
    }
    if (ci < cl.size() && !(nb < cl[ci])) {
      string d = dump();
      if (d != chk[str(nb)]) {
        printf("MISMATCH at %s\n%s\n%s\n", str(nb).c_str(), d.substr(0, 600).c_str(), chk[str(nb)].substr(0, 600).c_str());
        return 1;
      }
      okc++;
      ci++;
      if (ci == cl.size()) break;
    }
    if (!(ev & 0xfffff) && time(0) - tl >= 30) {
      tl = time(0);
      fprintf(stderr, "# events %.3e bounce %.4Le (10^%.1Lf) walls %zu nodes %zu time %ld", (double)ev, ld(nb), log10l(ld(nb)),
              st.size(), P.size() - fr.size(), (long)(tl - t0));
      for (auto& e : cnt) fprintf(stderr, "  %s: %llu", e.first.c_str(), e.second);
      fprintf(stderr, "\n");
    }
  }
  if (ck.size()) {
    save();
    HX = false;
    wr("RESULT", prog() + "\n" + (st.size() ? "first wall " + st.back().w : "no wall") + "\nsweeps " + str(nb) + "\n" +
                     dump(3).substr(0, 4000) + "\n");
  }
  printf("events %llu bounce %s (10^%.2Lf) checked %llu walls %zu time %ld\n", ev, str(nb).c_str(), log10l(ld(nb)), okc,
         st.size(), (long)(time(0) - t0));
  for (auto& e : cnt) printf("  %s: %llu\n", e.first.c_str(), e.second);
  if (getenv("DUMP")) printf("STATE %s %s\n", str(nb).c_str(), dump().c_str());
}
