// Jump finder for DeepMind's reductions (see README.md in this folder).
//
// The step function is the code that Lean compiled (dm_step). A state is a tree of constructors, numbers and stacks.
// Stacks are kept as runs: an entry repeated n times, or a block of entries repeated n times, is one cell with a count.
//
//  1. Run the step function. When the shape of the state (everything but the large numbers) comes back after k moves,
//     and came back k moves before that too, the k moves are a candidate cycle.
//  2. Prove it: run the same k moves once more on a state whose numbers are symbols. Every comparison, subtraction,
//     remainder and look at a stack cell that the code makes becomes a linear condition on the symbols. If the final
//     state has the shape of the first one, the cycle is a map x -> A x + b that is valid wherever the conditions hold.
//  3. Jump: count for how many rounds the conditions stay true, and apply the map that many times at once.
//  A proved cycle is itself one move, so cycles of cycles are found in the same way.
#include <gmp.h>
#include <setjmp.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include "rt.h"
using std::vector; using std::string;
typedef int64_t i64; typedef uint64_t u64; typedef __int128 i128;

struct Fail { const char* why; };                      // a proof attempt that does not work out
struct Blow { string why; };                           // the run cannot go on
static bool sym = false;                               // running on symbols?
void stuck(const char* why) { if (sym) throw Fail{why}; throw Blow{why}; }
static double now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

// ---------------------------------------------------------------- memory
char *hp, *hlim;
static char *area[2], *permp; static int cur = 0;
static const size_t AREA = size_t(6) << 30, STEPMAX = size_t(512) << 20;
static size_t gcat = size_t(16) << 20;
O alloc_slow(size_t) { stuck("one move used too much memory"); }
static u64 ticks = 0;
static inline void tick() { if (++ticks > 20000000) stuck("one move looks at too many stack entries"); }

// ---------------------------------------------------------------- numbers
struct Big { lean_object h; size_t n; mp_limb_t d[]; };
struct Z {
  mpz_t z;
  Z() { mpz_init(z); } Z(i64 v) { mpz_init_set_si(z, v); } Z(const Z& o) { mpz_init_set(z, o.z); }
  Z(Z&& o) noexcept { *z = *o.z; mpz_init(o.z); }
  ~Z() { mpz_clear(z); }
  Z& operator=(const Z& o) { mpz_set(z, o.z); return *this; }
  Z& operator=(Z&& o) noexcept { mpz_swap(z, o.z); return *this; }
};
static O val(O o);                                     // the ordinary value of a number that may be symbolic
static void toz(mpz_ptr r, O o) {
  o = val(o);
  if (isbox(o)) mpz_set_ui(r, (size_t)o >> 1);
  else if (o->m_tag == T_BIG) { mpz_t t; mpz_roinit_n(t, ((Big*)o)->d, ((Big*)o)->n); mpz_set(r, t); }
  else stuck("a number was expected");
}
static O fromz(mpz_srcptr z) {
  if (mpz_sgn(z) < 0) stuck("negative number");
  if (mpz_sizeinbase(z, 2) <= 62) return lean_box(mpz_get_ui(z));
  size_t n = mpz_size(z); Big* b = (Big*)alloc_raw(sizeof(Big) + 8 * n);
  b->h = {1, 0, 0, T_BIG}; b->n = n; memcpy(b->d, mpz_limbs_read(z), 8 * n);
  return (O)b;
}
static int cmpv(O a, O b) {
  a = val(a); b = val(b);
  if (BOTH(a, b)) return (size_t)a < (size_t)b ? -1 : a != b;
  static Z x, y; toz(x.z, a); toz(y.z, b); return mpz_cmp(x.z, y.z);
}
static bool isnum(O o) { return isbox(o) || o->m_tag == T_BIG || o->m_tag == T_SYM; }

// ---------------------------------------------------------------- symbols: linear forms in the variables y,
// where a number of the state is x = m y + r (m > 1 once the code has taken a remainder of it)
struct Form { vector<std::pair<int, i64>> t; i64 c = 0; };
struct Sym { lean_object h; O v; i64 c; size_t n; struct { i64 var, k; } t[]; };
struct Var { u64 key; O x; O y; i64 m, r; bool pinned; i64 pin; };
static vector<Var> vars;
static std::map<u64, i64> moduli;                      // variable -> modulus, kept over the restarts of one proof
static std::map<vector<std::pair<int, i64>>, i64> ge;  // conditions form >= 0: linear part -> least constant
static vector<Form> eqs;                               // conditions form = 0
struct Refine { u64 key; i64 m; };                     // restart the proof with a larger modulus

static i64 mulx(i64 a, i64 b) { i64 r; if (__builtin_mul_overflow(a, b, &r)) throw Fail{"coefficient overflow"}; return r; }
static i64 addx(i64 a, i64 b) { i64 r; if (__builtin_add_overflow(a, b, &r)) throw Fail{"coefficient overflow"}; return r; }
static i64 gcd(i64 a, i64 b) { a = a < 0 ? -a : a; b = b < 0 ? -b : b; while (b) { i64 t = a % b; a = b; b = t; } return a; }
static i64 fdiv(i64 a, i64 b) { i64 q = a / b; return q * b > a ? q - 1 : q; }
static i64 fmodi(i64 a, i64 b) { i64 r = a % b; return r < 0 ? r + b : r; }

static void addto(Form& f, const Form& g, i64 k) {     // f += k g
  if (!k) return;
  vector<std::pair<int, i64>> r; size_t i = 0, j = 0;
  while (i < f.t.size() || j < g.t.size()) {
    if (j == g.t.size() || (i < f.t.size() && f.t[i].first < g.t[j].first)) r.push_back(f.t[i++]);
    else if (i == f.t.size() || g.t[j].first < f.t[i].first) { r.push_back({g.t[j].first, mulx(k, g.t[j].second)}); j++; }
    else { i64 v = addx(f.t[i].second, mulx(k, g.t[j].second)); if (v) r.push_back({f.t[i].first, v}); i++; j++; }
  }
  f.t.swap(r); f.c = addx(f.c, mulx(k, g.c));
}
static void subpins(Form& f) {
  size_t w = 0;
  for (auto& p : f.t) if (vars[p.first].pinned) f.c = addx(f.c, mulx(p.second, vars[p.first].pin)); else f.t[w++] = p;
  f.t.resize(w);
}
static Form form(O o) {
  Form f;
  if (isbox(o)) { size_t v = (size_t)o >> 1; if (v >> 61) throw Fail{"huge constant"}; f.c = v; return f; }
  if (o->m_tag == T_BIG) throw Fail{"huge constant"};
  if (o->m_tag != T_SYM) throw Fail{"a number was expected"};
  Sym* s = (Sym*)o; f.c = s->c;
  for (size_t i = 0; i < s->n; i++) f.t.push_back({(int)s->t[i].var, s->t[i].k});
  subpins(f); return f;
}
static O val(O o) { return !isbox(o) && o->m_tag == T_SYM ? ((Sym*)o)->v : o; }
static O mksym(Form f, O v) {
  subpins(f);
  if (f.t.empty()) return v;
  Sym* s = (Sym*)alloc_raw(sizeof(Sym) + 16 * f.t.size());
  s->h = {1, 0, 0, T_SYM}; s->v = v; s->c = f.c; s->n = f.t.size();
  for (size_t i = 0; i < s->n; i++) { s->t[i].var = f.t[i].first; s->t[i].k = f.t[i].second; }
  return (O)s;
}
static void need_ge(Form f) {                          // the code relied on f >= 0
  subpins(f);
  if (f.t.empty()) { if (f.c < 0) throw Fail{"contradiction"}; return; }
  i64 g = 0; for (auto& p : f.t) g = gcd(g, p.second);
  for (auto& p : f.t) p.second /= g;
  f.c = fdiv(f.c, g);
  bool all = f.c >= 0; for (auto& p : f.t) if (p.second < 0) all = false;
  if (all) return;
  auto it = ge.find(f.t);
  if (it == ge.end()) { if (ge.size() > 400) throw Fail{"too many conditions"}; ge[f.t] = f.c; }
  else it->second = std::min(it->second, f.c);
}
static void need_eq(Form f) {                          // the code relied on f = 0
  subpins(f);
  if (f.t.empty()) { if (f.c) throw Fail{"contradiction"}; return; }
  if (f.t.size() == 1) {
    i64 k = f.t[0].second; if (f.c % k) throw Fail{"contradiction"};
    Var& v = vars[f.t[0].first]; v.pinned = true; v.pin = -f.c / k; return;
  }
  eqs.push_back(f);
}
static size_t pinval(O o) {                            // use a symbolic number as a constant
  O v = val(o); if (!isbox(v) || ((size_t)v >> 1) >> 40) throw Fail{"a large number was used as a constant"};
  Form f = form(o); f.c = addx(f.c, -(i64)((size_t)v >> 1)); need_eq(f); return (size_t)v >> 1;
}
static bool issym(O o) { return !isbox(o) && o->m_tag == T_SYM; }
size_t unbox_slow(O o) { if (issym(o)) return pinval(o); stuck("unbox"); }

static Z z1, z2, z3;
O add_slow(O a, O b) {
  toz(z1.z, a); toz(z2.z, b); mpz_add(z1.z, z1.z, z2.z); O v = fromz(z1.z);
  if (!issym(a) && !issym(b)) return v;
  Form f = form(a); addto(f, form(b), 1); return mksym(f, v);
}
O sub_slow(O a, O b) {
  int c = cmpv(a, b); O v = lean_box(0);
  if (c > 0) { toz(z1.z, a); toz(z2.z, b); mpz_sub(z1.z, z1.z, z2.z); v = fromz(z1.z); }
  if (!issym(a) && !issym(b)) return v;
  Form f = form(a); addto(f, form(b), -1);
  if (c < 0) { Form g; addto(g, f, -1); need_ge(g); return lean_box(0); }
  need_ge(f); return mksym(f, v);
}
O mul_slow(O a, O b) {
  toz(z1.z, a); toz(z2.z, b); mpz_mul(z1.z, z1.z, z2.z); O v = fromz(z1.z);
  if (!issym(a) && !issym(b)) return v;
  Form f = form(a), g = form(b);
  if (!f.t.empty() && !g.t.empty()) { if (cmpv(a, b) < 0) { pinval(a); f = form(a); } else { pinval(b); g = form(b); } }
  if (!f.t.empty()) std::swap(f, g);
  Form r; addto(r, g, f.c); return mksym(r, v);
}
static void refine_for(const Form& f, i64 d) {         // make every coefficient of f divisible by d, or restart
  for (auto& p : f.t) if (p.second % d) {
    Var& v = vars[p.first]; i64 m = mulx(v.m, d / gcd(p.second, d));
    if (m > 5040) throw Fail{"modulus too large"};
    throw Refine{v.key, m};
  }
}
static O divmod(O a, O b, bool wantq) {
  if (issym(b)) b = lean_box(pinval(b));
  toz(z1.z, a); toz(z2.z, b); O v;
  if (!mpz_sgn(z2.z)) return wantq ? lean_box(0) : a;
  if (wantq) mpz_fdiv_q(z1.z, z1.z, z2.z); else mpz_fdiv_r(z1.z, z1.z, z2.z);
  v = fromz(z1.z);
  if (!issym(a)) return v;
  if (!isbox(b) || ((size_t)b >> 1) > 5040) throw Fail{"division by a large number"};
  i64 d = (size_t)b >> 1; Form f = form(a); refine_for(f, d);
  if (!wantq) return v;                                // the same remainder for every value of the variables
  for (auto& p : f.t) p.second /= d;
  f.c = fdiv(f.c, d); return mksym(f, v);
}
O div_slow(O a, O b) { return divmod(a, b, true); }
O mod_slow(O a, O b) { return divmod(a, b, false); }
O shr_slow(O a, O b) {
  size_t k = lean_unbox(b);
  if (issym(a)) { if (k > 12) throw Fail{"division by a large number"}; return divmod(a, lean_box(size_t(1) << k), true); }
  toz(z1.z, a); mpz_fdiv_q_2exp(z1.z, z1.z, k); return fromz(z1.z);
}
O pow_slow(O a, O b) {
  size_t k = lean_unbox(b); if (issym(a)) a = lean_box(pinval(a));
  if (k > (size_t(1) << 28)) stuck("power too large");
  toz(z1.z, a); mpz_pow_ui(z1.z, z1.z, k); return fromz(z1.z);
}
bool eq_slow(O a, O b) {
  int c = cmpv(a, b);
  if (!issym(a) && !issym(b)) return !c;
  Form f; if (c >= 0) { f = form(a); addto(f, form(b), -1); } else { f = form(b); addto(f, form(a), -1); }
  if (c) { f.c = addx(f.c, -1); need_ge(f); } else need_eq(f);
  return !c;
}
bool le_slow(O a, O b) {
  int c = cmpv(a, b);
  if (!issym(a) && !issym(b)) return c <= 0;
  Form f; if (c <= 0) { f = form(b); addto(f, form(a), -1); } else { f = form(a); addto(f, form(b), -1); f.c = addx(f.c, -1); }
  need_ge(f); return c <= 0;
}

// ---------------------------------------------------------------- runs
// RUN: body, count, next. m_cs_sz: 0 the body is one entry (m_other: tag of its list constructor), 1 it is a chain of
// RUN cells. m_rc: 1 fresh, 2 folded. shape: hash of the shape of this cell and all below it; bh: of the body alone.
struct Run { lean_object h; O body, count, next; u64 shape[2], bh[2]; };
struct Lazy { lean_object h; size_t list, depth; };    // symbolic run: "list, from this depth on", not looked at yet
static inline Run* R(O o) { return (Run*)o; }
static inline bool isrun(O o) { return !isbox(o) && o->m_tag == T_RUN; }
static inline bool islazy(O o) { return !isbox(o) && o->m_tag == T_LAZY; }
static int BMAX = 3; static u64 LIT[2] = {1, 12};
static inline u64 mix(u64 h, u64 v) { h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdull; return h ^ (h >> 32); }
static bool inarena(O o) { return !isbox(o) && ((char*)o >= area[0] && (char*)o < area[0] + 2 * AREA); }
static inline bool constfun(O o) { return !isbox(o) && o->m_tag == T_CLOSURE && !inarena(o); }   // a fixed function in the state
static inline bool iscons(O o) { return !isbox(o) && o->m_tag >= 1 && o->m_tag < T_CLOSURE && o->m_other == 2 && o->m_cs_sz == 24; }

static u64 numclass(O o, int s) { return isbox(o) && ((size_t)o >> 1) <= LIT[s] ? (size_t)o : 0x77777; }
static u64 treehash(O o, int s) {
  if (isnum(o)) return numclass(o, s);
  if (o->m_tag == T_RUN) return mix(R(o)->shape[s], 5);
  if (o->m_tag >= T_CLOSURE) return 99;
  u64 h = mix(o->m_tag, o->m_other); size_t n = o->m_other, w = o->m_cs_sz / 8 - 1;
  for (size_t i = 0; i < n; i++) h = mix(h, treehash(objs(o)[i], s));
  for (size_t i = n; i < w; i++) h = mix(h, (size_t)objs(o)[i]);
  return h;
}
static O mkrun(O body, unsigned tag, unsigned blk, O count, O next, const u64* bh = nullptr) {
  Run* r = (Run*)alloc_raw(sizeof(Run)); r->h = {2, blk, tag, T_RUN}; r->body = body; r->count = count; r->next = next;
  for (int s = 0; s < 2; s++) {
    if (sym) { r->shape[s] = r->bh[s] = 0; continue; }
    r->bh[s] = bh && bh[s] ? bh[s] : (blk ? mix(R(body)->shape[s], 0xb10c) : mix(treehash(body, s), tag));
    r->shape[s] = mix(mix(r->bh[s], count == lean_box(1) ? 1 : 2), isbox(next) ? 0 : R(next)->shape[s]);
  }
  return (O)r;
}

static vector<vector<O>> mats, lazies; static vector<O> lists; static vector<vector<O>> ccells; static vector<char> ended;
static size_t nleafcap = 600;
static O newvar(O x, u64 key) {
  if (vars.size() >= nleafcap) throw Fail{"too many symbols"};
  Var v{key, x, x, 1, 0, false, 0};
  auto it = moduli.find(key);
  if (it != moduli.end()) {
    v.m = it->second; toz(z1.z, x); v.r = mpz_fdiv_q_ui(z1.z, z1.z, v.m); v.y = fromz(z1.z);
  }
  vars.push_back(v); Form f; f.t.push_back({(int)vars.size() - 1, v.m}); f.c = v.r;
  return mksym(f, x);
}
static O symtree(O o, u64& key) {
  if (isnum(o)) return newvar(o, key++);
  if (constfun(o)) return o;
  if (o->m_tag >= T_CLOSURE) throw Fail{"unexpected object in a stack entry"};
  size_t n = o->m_other, w = o->m_cs_sz / 8 - 1;
  O r = alloc_raw(o->m_cs_sz); memcpy(r, o, o->m_cs_sz);
  for (size_t i = 0; i < n && i < w; i++) objs(r)[i] = symtree(objs(o)[i], key);
  return r;
}
static O symcell(O c, u64& key, O next) {
  O body;
  if (R(c)->h.m_cs_sz) {
    vector<O> v; for (O p = R(c)->body; !isbox(p); p = R(p)->next) v.push_back(p);
    vector<O> s; for (O p : v) s.push_back(symcell(p, key, lean_box(0)));
    body = lean_box(0);
    for (size_t i = s.size(); i--;) { R(s[i])->next = body; body = s[i]; }
  } else body = symtree(R(c)->body, key);
  return mkrun(body, c->m_other, R(c)->h.m_cs_sz, newvar(R(c)->count, key++), next);
}
static O mklazy(size_t i, size_t d) {
  while (lazies[i].size() <= d) {
    Lazy* z = (Lazy*)alloc_raw(sizeof(Lazy)); z->h = {1, 0, 0, T_LAZY}; z->list = i; z->depth = lazies[i].size();
    lazies[i].push_back((O)z);
  }
  return lazies[i][d];
}
static O concrete_at(size_t i, size_t d) {             // the ordinary cell at that depth, or box 0
  auto& c = ccells[i];
  while (c.size() <= d) c.push_back(c.empty() ? lists[i] : isbox(c.back()) ? c.back() : R(c.back())->next);
  return c[d];
}
static O force(O o) {                                  // look at a cell: its numbers become symbols
  size_t i = ((Lazy*)o)->list, d = ((Lazy*)o)->depth;
  if (d < mats[i].size()) return mats[i][d];
  O c = concrete_at(i, d);
  if (isbox(c)) { ended[i] = 1; return lean_box(0); }
  if (d > 300) throw Fail{"looks too deep into a stack"};
  u64 key = (u64(i + 1) << 40) | (u64(d) << 20);
  O r = symcell(c, key, mklazy(i, d + 1)); mats[i].push_back(r); return r;
}
static O peek(O o) { return islazy(o) ? concrete_at(((Lazy*)o)->list, ((Lazy*)o)->depth) : o; }

static O chain(O block, O next) {                      // the cells of a block in front of next, unfolded
  vector<O> v; for (O p = block; !isbox(p); p = R(p)->next) v.push_back(p);
  for (size_t i = v.size(); i--;) { next = mkrun(R(v[i])->body, v[i]->m_other, v[i]->m_cs_sz, R(v[i])->count, next); next->m_rc = 1; }
  return next;
}
static O less1(O run) {                                // the list without one copy of the body of its first cell
  O c = R(run)->count;
  if (val(c) == lean_box(1)) { if (issym(c)) pinval(c); return R(run)->next; }
  if (issym(c)) { Form f = form(c); f.c = addx(f.c, -2); need_ge(f); }
  O r = mkrun(R(run)->body, run->m_other, run->m_cs_sz, lean_nat_sub(c, lean_box(1)), R(run)->next, R(run)->bh);
  r->m_rc = run->m_rc; return r;
}
static O open(O run) {                                 // make the first cell a single entry repeated
  while (run->m_cs_sz) { tick(); run = chain(R(run)->body, less1(run)); }
  return run;
}
unsigned tag_slow(O o) {
  if (o->m_tag == T_LAZY) { o = force(o); if (isbox(o)) return 0; }
  if (o->m_tag == T_RUN) {
    if (issym(R(o)->count)) { Form f = form(R(o)->count); f.c = addx(f.c, -1); need_ge(f); }
    if (o->m_cs_sz) { O p = R(o)->body; while (p->m_cs_sz) p = R(p)->body; return p->m_other; }
    return o->m_other;
  }
  if (o->m_tag == T_SYM) return pinval(o);
  stuck("tag of an unexpected object");
}
O get_slow(O o, unsigned i) {
  tick();
  if (o->m_tag == T_LAZY) o = force(o);
  if (!isrun(o)) stuck("field of an unexpected object");
  o = open(o);
  return i == 0 ? R(o)->body : less1(o);
}

static bool eqv(O a, O b);                             // same value? (symbols by their value; no conditions noted)
static bool eqcell(O a, O b) {
  a = peek(a); b = peek(b);
  return a->m_cs_sz == b->m_cs_sz && a->m_other == b->m_other && !cmpv(R(a)->count, R(b)->count) && eqv(R(a)->body, R(b)->body);
}
static bool eqv(O a, O b) {
  if (a == b) return true;
  a = peek(a); b = peek(b);
  bool na = isnum(a), nb = isnum(b);
  if (na || nb) return na && nb && !cmpv(a, b);
  if (a->m_tag != b->m_tag || a->m_other != b->m_other || a->m_cs_sz != b->m_cs_sz) return false;
  if (a->m_tag == T_RUN) {
    if (!sym && R(a)->bh[1] != R(b)->bh[1]) return false;
    for (;;) {
      if (isbox(a) || isbox(b)) return a == b;
      if (!isrun(a) || !isrun(b) || !eqcell(a, b)) return false;
      a = peek(R(a)->next); b = peek(R(b)->next);
    }
  }
  size_t n = a->m_other, w = a->m_cs_sz / 8 - 1;
  for (size_t i = 0; i < n; i++) if (!eqv(objs(a)[i], objs(b)[i])) return false;
  for (size_t i = n; i < w; i++) if (objs(a)[i] != objs(b)[i]) return false;
  return true;
}
static void same(O a, O b) {                           // note the conditions under which two equal values stay equal
  if (a == b) return;
  if (islazy(a)) a = force(a);
  if (islazy(b)) b = force(b);
  if (a == b) return;
  if (isnum(a)) { if (issym(a) || issym(b)) { Form f = form(a); addto(f, form(b), -1); need_eq(f); } return; }
  if (a->m_tag == T_RUN) {
    for (; !isbox(a); a = R(a)->next, b = R(b)->next) { same(R(a)->count, R(b)->count); same(R(a)->body, R(b)->body); }
    return;
  }
  for (size_t i = 0; i < a->m_other; i++) same(objs(a)[i], objs(b)[i]);
}
static O nxt(O c) { return peek(R(c)->next); }

static O fold(O p) {                                   // fold a repeated block at the top
  for (int b = 2; b <= BMAX; b++) {
    O c[8]; O q = p; int n = 0;
    while (n < b && isrun(q)) { c[n++] = q; q = nxt(q); }
    if (n < b || !isrun(q)) return p;
    if (q->m_cs_sz) {
      O w = R(q)->body; int i = 0;
      while (i < b && !isbox(w) && eqcell(c[i], w)) { i++; w = R(w)->next; }
      if (i < b || !isbox(w)) continue;
      if (sym) {                                       // the same walk, this time on symbols
        q = p; for (i = 0; i < b; i++) { if (islazy(q)) q = force(q); c[i] = q; q = R(q)->next; }
        if (islazy(q)) q = force(q);
        w = R(q)->body;
        for (i = 0; i < b; i++, w = R(w)->next) { same(R(c[i])->count, R(w)->count); same(R(c[i])->body, R(w)->body); }
      }
      return fold(mkrun(R(q)->body, 1, 1, lean_nat_add(R(q)->count, lean_box(1)), R(q)->next, R(q)->bh));
    }
    O e = q; int i = 0;
    while (i < b && isrun(e) && eqcell(c[i], e)) { i++; e = nxt(e); }
    if (i < b) continue;
    if (sym) {
      q = p; for (i = 0; i < b; i++) { if (islazy(q)) q = force(q); c[i] = q; q = R(q)->next; }
      e = q;
      for (i = 0; i < b; i++) { if (islazy(e)) e = force(e); same(R(c[i])->count, R(e)->count); same(R(c[i])->body, R(e)->body); e = R(e)->next; }
    }
    O body = lean_box(0);
    for (i = b; i--;) body = mkrun(R(c[i])->body, c[i]->m_other, c[i]->m_cs_sz, R(c[i])->count, body, R(c[i])->bh);
    return fold(mkrun(body, 1, 1, lean_box(2), e));
  }
  return p;
}
static O pushcell(O body, unsigned tag, unsigned blk, O count, O p) {
  O q = peek(p);
  if (isrun(q) && q->m_cs_sz == blk && q->m_other == tag && eqv(body, R(q)->body)) {
    if (islazy(p)) p = force(p);
    if (sym) same(body, R(p)->body);
    return fold(mkrun(R(p)->body, tag, blk, lean_nat_add(R(p)->count, count), R(p)->next, R(p)->bh));
  }
  return fold(mkrun(body, tag, blk, count, p));
}
static bool raw(O p) { return !isbox(p) && (iscons(p) || (isrun(p) && p->m_rc == 1)); }
static O norm(O p) {                                   // fold the fresh cells at the top of a list
  if (!raw(p)) return p;
  static vector<O> v; v.clear();
  while (raw(p)) { tick(); v.push_back(p); p = isrun(p) ? R(p)->next : objs(p)[1]; }
  for (size_t i = v.size(); i--;) {
    O c = v[i];
    p = isrun(c) ? pushcell(R(c)->body, c->m_other, c->m_cs_sz, R(c)->count, p) : pushcell(objs(c)[0], c->m_tag, 0, lean_box(1), p);
  }
  return p;
}

// ---------------------------------------------------------------- the state: a tree with lists at some places
static std::set<u64> listpath;                         // places where a list has been seen (an empty list looks like 0)
static O normroot(O o, u64 path) {
  if (isbox(o)) return o;
  if (o->m_tag == T_RUN || ((path != 1 || dm_root_list) && iscons(o))) { if (!sym) listpath.insert(path); return norm(o); }
  if (o->m_tag >= T_CLOSURE) return o;
  size_t n = o->m_other; O r = nullptr;
  path = path * 31 + o->m_tag + 1;
  for (size_t i = 0; i < n; i++) {
    O c = objs(o)[i], d = normroot(c, path * 31 + i + 1);
    if (d != c) { if (!r) { r = alloc_raw(o->m_cs_sz); memcpy(r, o, o->m_cs_sz); r->m_rc = 1; } objs(r)[i] = d; }
  }
  return r ? r : o;
}
static u64 roothash(O o, int s, bool first) {          // first: the first number is as a rule the mode of the machine
  if (isbox(o)) return first && ((size_t)o >> 1) < 64 ? (size_t)o : numclass(o, s);
  if (o->m_tag == T_BIG) return 0x77777;
  if (o->m_tag == T_RUN) return R(o)->shape[s];
  if (constfun(o)) return mix((size_t)o, 9);
  u64 h = mix(o->m_tag, 3); size_t n = o->m_other, w = o->m_cs_sz / 8 - 1;
  for (size_t i = 0; i < n; i++) h = mix(h, roothash(objs(o)[i], s, first && i == 0));
  for (size_t i = n; i < w; i++) h = mix(h, (size_t)objs(o)[i]);
  return h;
}

// Flat view of the top of a state: structure as a list of integers, numbers as a list of leaves.
struct Window { vector<i64> sig; vector<int> depth; vector<char> end; };
struct Flat {
  const Window* w; bool match, deep; size_t pos = 0; vector<i64> sig; vector<O> leaf; size_t nl = 0; vector<O> rest;
  // match: compare with w->sig while walking; deep: turn unseen cells into symbols, else read their plain values
  bool put(i64 v) { if (match) return pos < w->sig.size() && w->sig[pos++] == v; sig.push_back(v); return true; }
  O see(O o) { return islazy(o) ? (deep ? force(o) : peek(o)) : o; }
  bool tree(O o) {
    if (isnum(o)) { leaf.push_back(o); return put(-1); }
    if (constfun(o)) return put((i64)o);
    if (o->m_tag >= T_CLOSURE) return false;
    size_t n = o->m_other, k = o->m_cs_sz / 8 - 1;
    if (!put(o->m_tag * 256 + n)) return false;
    for (size_t i = 0; i < n; i++) if (!tree(objs(o)[i])) return false;
    for (size_t i = n; i < k; i++) if (!put((i64)objs(o)[i])) return false;
    return true;
  }
  bool cell(O c) {
    if (!put(c->m_cs_sz ? -3 : -10 - (i64)c->m_other)) return false;
    if (c->m_cs_sz) {
      for (O p = R(c)->body; !isbox(p); p = R(p)->next) if (!cell(p)) return false;
      if (!put(-4)) return false;
    } else if (!tree(R(c)->body)) return false;
    leaf.push_back(R(c)->count); return true;
  }
  bool list(O p) {
    size_t i = nl++;
    if (i >= w->depth.size() || !put(-2)) return false;
    for (int d = 0; d < w->depth[i]; d++) {
      p = see(p);
      if (!isrun(p) || !cell(p)) return false;
      p = R(p)->next;
    }
    if (w->end[i]) { p = see(p); if (p != lean_box(0) || !put(-5)) return false; }
    rest.push_back(p); return true;
  }
  bool root(O o, u64 path) {
    if (islazy(o) || isrun(o) || (o == lean_box(0) && listpath.count(path))) return list(o);
    if (isnum(o)) { leaf.push_back(o); return put(-1); }
    if (constfun(o)) return put((i64)o);
    size_t n = o->m_other, k = o->m_cs_sz / 8 - 1;
    if (!put(o->m_tag * 256 + n)) return false;
    path = path * 31 + o->m_tag + 1;
    for (size_t i = n; i < k; i++) if (!put((i64)objs(o)[i])) return false;
    for (size_t i = 0; i < n; i++) if (!root(objs(o)[i], path * 31 + i + 1)) return false;
    return true;
  }
};
// the same state with new numbers in the window
struct Build {
  const Window& w; const vector<O>& leaf; const vector<O>& rest; size_t p = 0, nl = 0;
  O tree(O o) {
    if (isnum(o)) return leaf[p++];
    if (constfun(o)) return o;
    O r = alloc_raw(o->m_cs_sz); memcpy(r, o, o->m_cs_sz);
    for (size_t i = 0; i < o->m_other; i++) objs(r)[i] = tree(objs(o)[i]);
    return r;
  }
  O cell(O c, O next) {
    O body;
    if (c->m_cs_sz) {
      vector<O> v; for (O q = R(c)->body; !isbox(q); q = R(q)->next) v.push_back(cell(q, lean_box(0)));
      body = lean_box(0); for (size_t i = v.size(); i--;) body = mkrun(R(v[i])->body, v[i]->m_other, v[i]->m_cs_sz, R(v[i])->count, body);
    } else body = tree(R(c)->body);
    O n = leaf[p++], r = mkrun(body, c->m_other, c->m_cs_sz, n, next); r->m_rc = 1; return r;
  }
  O list(O o) {
    size_t i = nl++; vector<O> v;
    for (int d = 0; d < w.depth[i]; d++) { if (islazy(o)) o = force(o); v.push_back(cell(o, lean_box(0))); o = R(o)->next; }
    O r = rest[i];
    for (size_t k = v.size(); k--;) { O m = mkrun(R(v[k])->body, v[k]->m_other, v[k]->m_cs_sz, R(v[k])->count, r); m->m_rc = 1; r = m; }
    return r;
  }
  O root(O o, u64 path) {
    if (islazy(o) || isrun(o) || (o == lean_box(0) && listpath.count(path))) return list(o);
    if (isnum(o)) return leaf[p++];
    if (constfun(o)) return o;
    O r = alloc_raw(o->m_cs_sz); memcpy(r, o, o->m_cs_sz);
    path = path * 31 + o->m_tag + 1;
    for (size_t i = 0; i < o->m_other; i++) objs(r)[i] = root(objs(o)[i], path * 31 + i + 1);
    return r;
  }
};
static O symroot(O o, u64 path, u64& key) {
  if (isrun(o) || (o == lean_box(0) && listpath.count(path))) {
    lists.push_back(o); mats.emplace_back(); lazies.emplace_back(); ccells.emplace_back(); ended.push_back(0);
    return mklazy(lists.size() - 1, 0);
  }
  if (isnum(o)) return newvar(o, key++);
  if (constfun(o)) return o;
  if (o->m_tag >= T_CLOSURE) throw Fail{"unexpected object in the state"};
  O r = alloc_raw(o->m_cs_sz); memcpy(r, o, o->m_cs_sz);
  path = path * 31 + o->m_tag + 1;
  for (size_t i = 0; i < o->m_other; i++) objs(r)[i] = symroot(objs(o)[i], path * 31 + i + 1, key);
  return r;
}

// ---------------------------------------------------------------- rules
struct Op { int rule; i64 plain; vector<Form> y; Form n; };  // a use of an earlier rule, or `plain` single steps
struct Cond { Form f, g; int kind; };                  // f >= 0; g = change of f in one round; kind see classify
struct Rule {
  Window w; vector<i64> m, r; vector<char> pinned; vector<i64> pin;
  vector<Cond> ge, eq;
  bool shift;                                          // x -> x + d (else a general linear map)
  vector<i64> d; vector<Form> out;                     // both in the variables y
  vector<Op> ops; int level; i64 plain; bool endless; bool count_exact;
  u64 tried = 0, used = 0; bool dead = false;
};
static vector<std::unique_ptr<Rule>> rules;
static std::unordered_map<u64, vector<int>> bucket;
// Where a rule is filed: constructor, small fields and, if the rule needs one value there (mode), the first number.
static u64 bucketkey(O o, bool mode) {
  o = val(o); if (isnum(o)) return mode && isbox(o) && ((size_t)o >> 1) < 64 ? (size_t)o : 12345;
  if (o->m_tag >= T_CLOSURE) return 7;
  u64 h = mix(o->m_tag, 7); size_t n = o->m_other, w = o->m_cs_sz / 8 - 1;
  for (size_t i = n; i < w; i++) h = mix(h, (size_t)objs(o)[i]);
  if (n && mode) { O l = val(objs(o)[0]); if (isbox(l) && ((size_t)l >> 1) < 64) h = mix(h, (size_t)l); }
  return h;
}
static bool usegeneral = true;

static void evalz(mpz_ptr r, const Form& f, const vector<Z>& y) {
  mpz_set_si(r, f.c);
  for (auto& p : f.t) if (p.second >= 0) mpz_addmul_ui(r, y[p.first].z, p.second); else mpz_submul_ui(r, y[p.first].z, -p.second);
}
struct Match { Flat fl; vector<Z> y; Z n; vector<i64> yi; bool small; int best = -1; bool endless = false; };

static bool residues(const Rule& r, Match& m) {
  size_t k = m.fl.leaf.size(); m.small = true;
  for (size_t j = 0; j < k; j++) if (!isbox(val(m.fl.leaf[j]))) m.small = false;
  if (m.small) {
    m.yi.resize(k);
    for (size_t j = 0; j < k; j++) {
      i64 x = (size_t)val(m.fl.leaf[j]) >> 1;
      if (r.pinned[j] && (x - r.r[j]) != r.pin[j] * r.m[j]) return false;
      if (r.m[j] > 1) { if (x % r.m[j] != r.r[j]) return false; x /= r.m[j]; }
      m.yi[j] = x;
    }
    return true;
  }
  m.y.resize(k);
  for (size_t j = 0; j < k; j++) {
    toz(m.y[j].z, m.fl.leaf[j]);
    if (r.m[j] > 1 && mpz_fdiv_q_ui(m.y[j].z, m.y[j].z, r.m[j]) != (u64)r.r[j]) return false;
    if (r.pinned[j] && mpz_cmp_si(m.y[j].z, r.pin[j])) return false;
  }
  return true;
}
static i128 eval128(const Form& f, const vector<i64>& y) { i128 v = f.c; for (auto& p : f.t) v += (i128)p.second * y[p.first]; return v; }

// How many rounds may be done at once from this state: 0 if the rule does not apply.
static bool rounds(const Rule& r, Match& m) {
  if (!residues(r, m)) return false;
  m.best = -1; m.endless = false;
  if (m.small) {
    i128 n = -1;
    for (auto& c : r.eq) { if (eval128(c.f, m.yi)) return false; if (c.kind == 1 && eval128(c.g, m.yi)) return false; }
    for (size_t i = 0; i < r.ge.size(); i++) {
      auto& c = r.ge[i]; i128 v = eval128(c.f, m.yi); if (v < 0) return false;
      if (c.kind == 0) continue;
      i128 g = eval128(c.g, m.yi);
      if (c.kind == 2) { if (g < 0) return false; continue; }
      if (g < 0) { i128 k = v / -g + 1; if (n < 0 || k < n) { n = k; m.best = i; } }
    }
    if (n < 0) { m.endless = true; return false; }
    if (n > INT64_MAX) return false;
    mpz_set_si(m.n.z, (i64)n); return true;
  }
  static Z v, g; bool have = false;
  for (auto& c : r.eq) { evalz(v.z, c.f, m.y); if (mpz_sgn(v.z)) return false; if (c.kind == 1) { evalz(g.z, c.g, m.y); if (mpz_sgn(g.z)) return false; } }
  for (size_t i = 0; i < r.ge.size(); i++) {
    auto& c = r.ge[i]; evalz(v.z, c.f, m.y); if (mpz_sgn(v.z) < 0) return false;
    if (c.kind == 0) continue;
    evalz(g.z, c.g, m.y);
    if (c.kind == 2) { if (mpz_sgn(g.z) < 0) return false; continue; }
    if (mpz_sgn(g.z) < 0) {
      mpz_neg(g.z, g.z); mpz_fdiv_q(v.z, v.z, g.z); mpz_add_ui(v.z, v.z, 1);
      if (!have || mpz_cmp(v.z, m.n.z) < 0) { mpz_set(m.n.z, v.z); m.best = i; have = true; }
    }
  }
  m.endless = !have; return have;
}
static size_t BITCAP = size_t(1) << 25;                // stop when a number passes this many bits
struct Cap { double log2n; };

static bool try_rule(Rule& r, O s, Match& m) {
  m.fl = Flat{&r.w, true, false}; r.tried++;
  return m.fl.root(s, 1) && m.fl.pos == r.w.sig.size() && rounds(r, m);
}
static O apply(const Rule& r, O s, Match& m) {
  size_t k = m.fl.leaf.size(); vector<O> nl(k);
  if (!m.small) ; else { m.y.resize(k); for (size_t j = 0; j < k; j++) mpz_set_si(m.y[j].z, m.yi[j]); }
  static Z t;
  if (r.shift) {
    for (size_t j = 0; j < k; j++) {
      if (r.pinned[j] || !r.d[j]) { nl[j] = m.fl.leaf[j]; continue; }
      mpz_mul_si(t.z, m.n.z, r.d[j]); mpz_add(t.z, t.z, m.y[j].z); mpz_mul_ui(t.z, t.z, r.m[j]); mpz_add_ui(t.z, t.z, r.r[j]);
      nl[j] = fromz(t.z);
    }
  } else {
    // x -> A x + b, n times, by repeated squaring of the affine map
    vector<int> id; vector<int> at(k, -1);
    for (size_t j = 0; j < k; j++) if (!r.pinned[j]) { at[j] = id.size(); id.push_back(j); }
    size_t q = id.size();
    typedef vector<vector<Z>> M; M a(q + 1, vector<Z>(q + 1));
    for (size_t i = 0; i < q; i++) { for (auto& p : r.out[id[i]].t) mpz_set_si(a[i][at[p.first]].z, p.second); mpz_set_si(a[i][q].z, r.out[id[i]].c); }
    mpz_set_si(a[q][q].z, 1);
    vector<Z> x(q + 1); for (size_t i = 0; i < q; i++) x[i] = m.y[id[i]]; mpz_set_si(x[q].z, 1);
    size_t bits = mpz_sizeinbase(m.n.z, 2);
    for (size_t b = 0; b < bits; b++) {
      if (mpz_tstbit(m.n.z, b)) {
        vector<Z> z(q + 1);
        for (size_t i = 0; i <= q; i++) for (size_t j = 0; j <= q; j++) if (mpz_sgn(a[i][j].z)) mpz_addmul(z[i].z, a[i][j].z, x[j].z);
        x.swap(z);
      }
      if (b + 1 == bits) break;
      M c(q + 1, vector<Z>(q + 1));
      for (size_t i = 0; i <= q; i++) for (size_t l = 0; l <= q; l++) if (mpz_sgn(a[i][l].z)) for (size_t j = 0; j <= q; j++)
        if (mpz_sgn(a[l][j].z)) mpz_addmul(c[i][j].z, a[i][l].z, a[l][j].z);
      a.swap(c);
      for (auto& row : a) for (auto& e : row) if (mpz_sizeinbase(e.z, 2) > BITCAP) { long e2; double f = mpz_get_d_2exp(&e2, m.n.z); throw Cap{log2(f) + e2}; }
    }
    for (size_t j = 0; j < k; j++) {
      if (r.pinned[j]) { nl[j] = m.fl.leaf[j]; continue; }
      mpz_mul_ui(t.z, x[at[j]].z, r.m[j]); mpz_add_ui(t.z, t.z, r.r[j]); nl[j] = fromz(t.z);
    }
  }
  Build b{r.w, nl, m.fl.rest}; return normroot(b.root(s, 1), 1);
}

// number of single steps in n rounds from y: exact for shift rules (the cost of a round is a polynomial in the round)
static void cost(const Rule& r, const vector<Z>& y, const Z& n, Z& out, bool& exact) {
  if (r.level == 1) { mpz_mul_si(out.z, n.z, r.plain); return; }
  if (!r.shift || !r.count_exact) { mpz_mul_si(out.z, n.z, r.plain + 1); exact = false; return; }
  int L = r.level; vector<Z> c(L), yi = y; Z t, u, bin(1);
  for (int i = 0; i < L; i++) {
    mpz_set_si(c[i].z, 0);
    for (auto& o : r.ops) {
      if (o.rule < 0) { mpz_add_ui(c[i].z, c[i].z, o.plain); continue; }
      vector<Z> w(o.y.size()); for (size_t j = 0; j < w.size(); j++) evalz(w[j].z, o.y[j], yi);
      evalz(u.z, o.n, yi); cost(*rules[o.rule], w, u, t, exact); mpz_add(c[i].z, c[i].z, t.z);
    }
    for (size_t j = 0; j < yi.size(); j++) if (r.d[j]) mpz_set_si(t.z, r.d[j]), mpz_add(yi[j].z, yi[j].z, t.z);
  }
  mpz_set_si(out.z, 0);                                // sum over the rounds from the finite differences
  for (int i = 0; i < L; i++) {
    mpz_sub_ui(u.z, n.z, i); mpz_mul(bin.z, bin.z, u.z); mpz_divexact_ui(bin.z, bin.z, i + 1);
    mpz_addmul(out.z, c[0].z, bin.z);
    for (int j = 0; j + 1 < L - i; j++) mpz_sub(c[j].z, c[j + 1].z, c[j].z);
  }
}

// ---------------------------------------------------------------- the moves of a run
static int find_rule(O s, Match& m) {
  u64 last = 0;
  for (bool mode : {true, false}) {
    u64 key = bucketkey(s, mode); if (!mode && key == last) break;
    last = key; auto it = bucket.find(key); if (it == bucket.end()) continue;
    auto& v = it->second;
    for (size_t i = v.size(); i--;) if (!rules[v[i]]->dead && try_rule(*rules[v[i]], s, m)) return v[i];
  }
  return -1;
}
static O plain_step(O s) {
  O t = dm_step(s);
  if (isbox(t)) return nullptr;
  return normroot(objs(t)[0], 1);
}

// one use of rule r inside a proof: match on symbols, note its conditions, move the symbols
static O sym_apply(int id, O s, vector<Op>& ops) {
  Rule& r = *rules[id];
  if (!r.shift) throw Fail{"a cycle that uses a rule with multiplication"};
  Match m; if (!try_rule(r, s, m)) throw Fail{"rule does not match on symbols"};
  Z n = m.n; int best = m.best;
  Flat f{&r.w, true, true};
  if (!f.root(s, 1)) throw Fail{"rule does not match on symbols"};
  size_t k = f.leaf.size(); Op op; op.rule = id; op.plain = 0; op.y.resize(k);
  for (size_t j = 0; j < k; j++) {
    Form g = form(f.leaf[j]);
    if (r.pinned[j]) { g.c = addx(g.c, -addx(r.r[j], mulx(r.pin[j], r.m[j]))); need_eq(g); op.y[j].c = r.pin[j]; continue; }
    g.c = addx(g.c, -r.r[j]);
    if (r.m[j] > 1) {
      refine_for(g, r.m[j]); if (g.c % r.m[j]) throw Fail{"residue"};
      for (auto& p : g.t) p.second /= r.m[j];
      g.c /= r.m[j];
    }
    op.y[j] = g;
  }
  auto sub = [&](const Form& c) { Form g; g.c = c.c; for (auto& p : c.t) addto(g, op.y[p.first], p.second); subpins(g); return g; };
  for (auto& c : r.eq) need_eq(sub(c.f));
  // rounds: from the condition that runs out first
  auto& b = r.ge[best]; i64 g = -b.g.c; Form nf = sub(b.f);
  refine_for(nf, g); for (auto& p : nf.t) p.second /= g;
  nf.c = addx(fdiv(nf.c, g), 1);
  { Form one = nf; one.c = addx(one.c, -1); need_ge(one); }
  for (size_t i = 0; i < r.ge.size(); i++) {
    Form v = sub(r.ge[i].f); need_ge(v);
    if ((int)i != best && r.ge[i].g.c < 0) { addto(v, nf, r.ge[i].g.c); v.c = addx(v.c, -r.ge[i].g.c); need_ge(v); }
  }
  op.n = nf; vector<O> nl(k); static Z t;
  for (size_t j = 0; j < k; j++) {
    if (r.pinned[j] || !r.d[j]) { nl[j] = f.leaf[j]; continue; }
    Form x = form(f.leaf[j]); addto(x, nf, mulx(r.d[j], r.m[j]));
    toz(t.z, f.leaf[j]); mpz_addmul_ui(t.z, n.z, 0); Z q; mpz_mul_si(q.z, n.z, r.d[j] * r.m[j]); mpz_add(t.z, t.z, q.z);
    nl[j] = mksym(x, fromz(t.z));
  }
  Build bd{r.w, nl, f.rest}; ops.push_back(std::move(op));
  return normroot(bd.root(s, 1), 1);
}

static u64 debugfail = 0; static void show(O o, string& s, size_t cap); static string formstr(const Form& f);
struct Again { i64 mult; };                            // the cycle must be taken several times to keep the residues
static std::unique_ptr<Rule> prove_once(O s, i64 k) {
  vars.clear(); ge.clear(); eqs.clear(); lists.clear(); mats.clear(); lazies.clear(); ccells.clear(); ended.clear();
  u64 key = 1; vector<Op> ops; int level = 1; i64 plain = 0;
  O init = symroot(s, 1, key), c = init;
  for (i64 i = 0; i < k; i++) {
    Match m; int id = find_rule(c, m);
    if (id >= 0) { c = sym_apply(id, c, ops); level = std::max(level, rules[id]->level + 1); }
    else {
      ticks = 0; c = plain_step(c); if (!c) throw Fail{"halts"};
      plain++; if (ops.empty() || ops.back().rule >= 0) { Op o; o.rule = -1; o.plain = 0; ops.push_back(o); }
      ops.back().plain++;
    }
  }
  if (level > 7) throw Fail{"nested too deep"};
  std::unique_ptr<Rule> r(new Rule); r->level = level; r->plain = plain; r->count_exact = true;
  for (size_t i = 0; i < lists.size(); i++) { r->w.depth.push_back(mats[i].size()); r->w.end.push_back(ended[i]); }
  Flat a{&r->w, false, true}; if (!a.root(init, 1)) throw Fail{"window"};
  r->w.sig = a.sig;
  Flat b{&r->w, true, true}; if (!b.root(c, 1) || b.pos != r->w.sig.size()) throw Fail{"the final shape differs"};
  for (size_t i = 0; i < lists.size(); i++) {
    if (mats[i].size() != (size_t)r->w.depth[i]) throw Fail{"the final shape differs"};
    if (ended[i]) { if (!r->w.end[i]) throw Fail{"the final shape differs"}; continue; }
    O t = b.rest[i];
    if (!islazy(t) || ((Lazy*)t)->list != i || ((Lazy*)t)->depth != (size_t)r->w.depth[i]) throw Fail{"the final shape differs"};
  }
  size_t q = a.leaf.size(); if (q != vars.size()) throw Fail{"internal: leaves"};
  vector<int> pos(q);                                  // variable -> place among the leaves
  vector<int> var(q);
  for (size_t j = 0; j < q; j++) {
    O l = a.leaf[j]; if (!issym(l) || ((Sym*)l)->n != 1) throw Fail{"internal: leaf"};
    var[j] = ((Sym*)l)->t[0].var; pos[var[j]] = j;
  }
  for (size_t j = 0; j < q; j++) if (vars[var[j]].pinned && cmpv(a.leaf[j], b.leaf[j])) throw Fail{"a fixed number changes"};
  // new values of the variables, as forms in the old ones (in variable order)
  vector<Form> to(q); i64 mult = 1;
  for (size_t j = 0; j < q; j++) {
    Var& v = vars[var[j]]; Form f = form(b.leaf[j]);
    if (!v.pinned) refine_for(f, v.m);
    f.c = addx(f.c, -v.r);
    if (!v.pinned && f.c % v.m) { mult = mult / gcd(mult, v.m) * (v.m / gcd(f.c, v.m)); continue; }
    if (v.pinned) { f.c = addx(f.c, -mulx(v.pin, v.m)); need_eq(f); to[var[j]].c = v.pin; continue; }
    for (auto& p : f.t) p.second /= v.m;
    f.c /= v.m; to[var[j]] = f;
  }
  if (mult > 1) throw Again{mult};
  // equalities (and fixed values) must hold again after the round; what that takes is added to them until it is closed
  for (int rounds = 0;; rounds++) {
    if (rounds > 12) throw Fail{"an equality does not last"};
    vector<Form> e; for (bool again = true; again;) {  // bring the equalities into echelon form; fixed values drop out
      again = false; e.swap(eqs); eqs.clear(); size_t pins = 0; for (auto& v : vars) pins += v.pinned;
      vector<Form> kept;
      for (auto f : e) {
        subpins(f);
        for (auto& k : kept) { i64 c = 0; for (auto& p : f.t) if (p.first == k.t[0].first) c = p.second; if (c) { Form g; addto(g, f, k.t[0].second); addto(g, k, -c); f = g; } }
        i64 g = f.c; for (auto& p : f.t) g = gcd(g, p.second);
        if (g > 1) { for (auto& p : f.t) p.second /= g; f.c /= g; }
        if (f.t.empty()) { if (f.c) throw Fail{"contradiction"}; continue; }
        if (f.t.size() == 1) need_eq(f); else kept.push_back(f);
      }
      eqs = kept; size_t after = 0; for (auto& v : vars) after += v.pinned;
      again = after != pins; e.clear();
    }
    size_t pins = 0, n = eqs.size(); for (auto& v : vars) pins += v.pinned;
    vector<Form> need;
    for (size_t i = 0; i < q; i++) if (vars[i].pinned) { Form f = to[i]; subpins(f); f.c = addx(f.c, -vars[i].pin); need.push_back(f); }
    for (auto& f : eqs) { Form h; h.c = f.c; for (auto& p : f.t) addto(h, to[p.first], p.second); subpins(h); need.push_back(h); }
    bool more = false; Z t, u;
    for (auto& h : need) {
      Form f = h;
      for (auto& k : eqs) { i64 c = 0; for (auto& p : f.t) if (p.first == k.t[0].first) c = p.second; if (c) { Form g; addto(g, f, k.t[0].second); addto(g, k, -c); f = g; } }
      subpins(f);
      if (f.t.empty()) { if (f.c) throw Fail{"a fixed number changes"}; continue; }
      mpz_set_si(t.z, f.c); for (auto& p : f.t) { toz(u.z, vars[p.first].y); mpz_mul_si(u.z, u.z, p.second); mpz_add(t.z, t.z, u.z); }
      if (mpz_sgn(t.z)) throw Fail{"an equality does not last"};
      need_eq(f); more = true;
    }
    if (!more && n == eqs.size()) { size_t after = 0; for (auto& v : vars) after += v.pinned; if (after == pins) break; }
  }
  // everything below is in leaf order
  auto tr = [&](Form f) { subpins(f); for (auto& p : f.t) p.first = pos[p.first]; std::sort(f.t.begin(), f.t.end()); return f; };
  r->out.resize(q); r->shift = true;
  for (size_t j = 0; j < q; j++) {
    Var& v = vars[var[j]]; r->m.push_back(v.m); r->r.push_back(v.r); r->pinned.push_back(v.pinned); r->pin.push_back(v.pin); r->d.push_back(0);
    if (v.pinned) { r->out[j].c = v.pin; continue; }
    Form f = r->out[j] = tr(to[var[j]]);
    if (f.t.size() == 1 && f.t[0].first == (int)j && f.t[0].second == 1) r->d[j] = f.c; else r->shift = false;
  }
  if (!r->shift && !usegeneral) throw Fail{"multiplication"};
  auto change = [&](const Form& f) {                   // f(out) - f
    Form g; g.c = f.c; for (auto& p : f.t) addto(g, r->out[p.first], p.second);
    addto(g, f, -1); return g;
  };
  auto fixed = [&](const Form& g) { for (auto& p : g.t) if (r->out[p.first].t.size() != 1 || r->out[p.first].t[0] != p || true) {
      auto& o = r->out[p.first]; if (o.c || o.t.size() != 1 || o.t[0].first != p.first || o.t[0].second != 1) return false; } return true; };
  auto pos0 = [](const Form& g) { if (g.c < 0) return false; for (auto& p : g.t) if (p.second < 0) return false; return true; };
  for (auto& e : eqs) { Form f = tr(e); if (!f.t.empty()) r->eq.push_back(Cond{f, Form(), 0}); }
  bool falls = false;
  for (auto& e : ge) {
    Form e0; e0.t = e.first; e0.c = e.second; Form f = tr(e0);
    if (f.t.empty()) { if (f.c < 0) throw Fail{"contradiction"}; continue; }
    if (pos0(f)) continue;
    // kind 0: stays true; 1: changes by a fixed amount each round; 2: grows if it grows in the first round
    Form g = change(f); Cond c{f, g, 0};
    if (pos0(g)) c.kind = 0;
    else if (g.t.empty() || fixed(g)) { c.kind = 1; falls = true; }
    else if (pos0(change(g))) { c.kind = 2; falls = true; }
    else throw Fail{"a condition whose end cannot be computed"};
    r->ge.push_back(c);
  }
  r->endless = !falls;
  for (auto& o : ops) { o.n = tr(o.n); for (auto& f : o.y) f = tr(f); r->ops.push_back(o); }
  return r;
}
static std::map<string, u64> whynot;
static std::unique_ptr<Rule> prove(O s, i64 k, i64 kmax) {
  char* save = hp; std::unique_ptr<Rule> r; moduli.clear(); i64 mult = 1; const char* why = nullptr;
  for (int tries = 0; tries < 12; tries++) {
    sym = true;
    try { r = prove_once(s, k * mult); why = nullptr; }
    catch (Refine& f) { moduli[f.key] = f.m; why = "too many restarts"; }
    catch (Again& a) { mult *= a.mult; why = "cycle too long to keep the residues"; if (k * mult > kmax) tries = 99; }
    catch (Fail& f) { why = f.why; tries = 99; }
    sym = false; hp = save;
    if (r) break;
  }
  if (!r) {
    whynot[why]++;
    if (debugfail && whynot[why] <= debugfail) {
      string a, b; O c = s; show(s, a, 300);
      for (i64 i = 0; i < k; i++) { Match m; int id = find_rule(c, m); printf("%s", id >= 0 ? ("[" + std::to_string(id) + "]").c_str() : "."); try { c = id >= 0 ? apply(*rules[id], c, m) : plain_step(c); } catch (Cap&) { break; } if (!c) break; }
      if (c) show(c, b, 300);
      printf("\nFAIL (%s) k=%ld\n  %s\n  %s\n", why, (long)k, a.c_str(), b.c_str()); hp = save;
    }
  }
  return r;
}

// ---------------------------------------------------------------- collector
static O copyobj(O o, char*& to) {
  if (!inarena(o)) return o;
  if (o->m_tag == T_FWD) return objs(o)[0];
  size_t n;
  switch (o->m_tag) {
    case T_RUN: n = sizeof(Run); break;
    case T_BIG: n = sizeof(Big) + 8 * ((Big*)o)->n; break;
    case T_CLOSURE: case T_ARRAY: stuck("unexpected object in the state");
    default: n = o->m_cs_sz;
  }
  O r = (O)to; memcpy(r, o, n); to += n; o->m_tag = T_FWD; objs(o)[0] = r; return r;
}
static O collect(O s) {
  char *base = area[1 - cur], *to = base, *scan = base; s = copyobj(s, to);
  while (scan < to) {
    O o = (O)scan;
    if (o->m_tag == T_RUN) { for (int i = 0; i < 3; i++) objs(o)[i] = copyobj(objs(o)[i], to); scan += sizeof(Run); }
    else if (o->m_tag == T_BIG) scan += sizeof(Big) + 8 * ((Big*)o)->n;
    else { for (size_t i = 0; i < o->m_other; i++) objs(o)[i] = copyobj(objs(o)[i], to); scan += o->m_cs_sz; }
  }
  cur = 1 - cur; hp = to; gcat = std::max(size_t(16) << 20, 4 * size_t(to - base)); hlim = area[cur] + std::min(AREA, gcat + STEPMAX);
  return s;
}

// ---------------------------------------------------------------- library functions
static O cell_of(O l) { if (islazy(l)) l = force(l); return l; }
static O fresh(O c, O count, O next) { O r = mkrun(R(c)->body, c->m_other, c->m_cs_sz, count, next); r->m_rc = 1; return r; }
static vector<O> cells(O l) { vector<O> v; for (l = cell_of(l); !isbox(l); l = cell_of(isrun(l) ? R(l)->next : objs(l)[1])) { tick(); v.push_back(l); } return v; }
O once_slow(O* loc, lean_once_cell_t* t, O (*init)(void)) {
  bool k = sym; sym = false; char *h = hp, *l = hlim; hp = permp; hlim = permp + (size_t(1) << 26);
  O r = init(); permp = hp; hp = h; hlim = l; sym = k; *loc = r; t->state = 1; return r;
}
O lean_alloc_closure(void* f, unsigned arity, unsigned fixed) {
  auto c = (lean_closure_object*)alloc_raw(sizeof(lean_closure_object) + 8 * arity);
  c->m_header = {1, 0, 0, T_CLOSURE}; c->m_fun = f; c->m_arity = arity; c->m_num_fixed = fixed; return (O)c;
}
O lean_apply_n(O fo, unsigned n, O* a) {
  auto f = (lean_closure_object*)fo; unsigned k = f->m_num_fixed; O x[16];
  for (unsigned i = 0; i < k; i++) x[i] = f->m_objs[i];
  if (k + n < f->m_arity) {
    auto g = (lean_closure_object*)lean_alloc_closure(f->m_fun, f->m_arity, k + n);
    for (unsigned i = 0; i < k; i++) g->m_objs[i] = x[i];
    for (unsigned i = 0; i < n; i++) g->m_objs[k + i] = a[i];
    return (O)g;
  }
  unsigned u = f->m_arity - k; for (unsigned i = 0; i < u; i++) x[k + i] = a[i];
  O r;
  switch (f->m_arity) {
    case 1: r = ((O(*)(O))f->m_fun)(x[0]); break;
    case 2: r = ((O(*)(O, O))f->m_fun)(x[0], x[1]); break;
    case 3: r = ((O(*)(O, O, O))f->m_fun)(x[0], x[1], x[2]); break;
    case 4: r = ((O(*)(O, O, O, O))f->m_fun)(x[0], x[1], x[2], x[3]); break;
    case 5: r = ((O(*)(O, O, O, O, O))f->m_fun)(x[0], x[1], x[2], x[3], x[4]); break;
    case 6: r = ((O(*)(O, O, O, O, O, O))f->m_fun)(x[0], x[1], x[2], x[3], x[4], x[5]); break;
    case 7: r = ((O(*)(O, O, O, O, O, O, O))f->m_fun)(x[0], x[1], x[2], x[3], x[4], x[5], x[6]); break;
    case 8: r = ((O(*)(O, O, O, O, O, O, O, O))f->m_fun)(x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]); break;
    default: stuck("closure with many arguments");
  }
  return u < n ? lean_apply_n(r, n - u, a + u) : r;
}
static O mkarray(size_t n) {
  auto a = (lean_array_object*)alloc_raw(sizeof(lean_array_object) + 8 * n);
  a->m_header = {1, 0, 0, T_ARRAY}; a->m_size = a->m_capacity = n; return (O)a;
}
#define ARR(o) ((lean_array_object*)(o))
O lean_mk_empty_array_with_capacity(O) { return mkarray(0); }
O lean_array_push(O a, O x) { size_t n = ARR(a)->m_size; O r = mkarray(n + 1); memcpy(ARR(r)->m_data, ARR(a)->m_data, 8 * n); ARR(r)->m_data[n] = x; return r; }
static O cons(O x, O l) { O r = lean_alloc_ctor(1, 2, 0); objs(r)[0] = x; objs(r)[1] = l; return r; }
O lean_array_to_list(O a) { O r = lean_box(0); for (size_t i = ARR(a)->m_size; i--;) r = cons(ARR(a)->m_data[i], r); return r; }
O lean_array_mk(O l) {
  vector<O> v; while (lean_obj_tag(l)) { tick(); v.push_back(lean_ctor_get(l, 0)); l = lean_ctor_get(l, 1); }
  O r = mkarray(v.size()); for (size_t i = 0; i < v.size(); i++) ARR(r)->m_data[i] = v[i]; return r;
}
extern "C" {
O l_List_appendTR___redArg(O a, O b) {
  vector<O> v = cells(a);
  for (size_t i = v.size(); i--;) b = isrun(v[i]) ? fresh(v[i], R(v[i])->count, b) : cons(objs(v[i])[0], b);
  return b;
}
O l_List_replicateTR___redArg(O n, O x) {
  if (lean_nat_dec_eq(n, lean_box(0))) return lean_box(0);
  if (issym(n)) { Form f = form(n); f.c = addx(f.c, -1); need_ge(f); }
  O r = mkrun(x, 1, 0, n, lean_box(0)); r->m_rc = 1; return r;
}
static O length_of(O l) {
  O n = lean_box(0);
  for (O c : cells(l)) n = lean_nat_add(n, isrun(c) ? (c->m_cs_sz ? lean_nat_mul(R(c)->count, length_of(R(c)->body)) : R(c)->count) : lean_box(1));
  return n;
}
O l_List_lengthTR___redArg(O l) { return length_of(l); }
O l_List_reverse___redArg(O l) {
  O r = lean_box(0);
  for (O c : cells(l)) {
    if (!isrun(c)) { r = cons(objs(c)[0], r); continue; }
    O b = R(c)->body;
    if (c->m_cs_sz) { b = l_List_reverse___redArg(b); }
    r = mkrun(b, c->m_other, c->m_cs_sz, R(c)->count, r); r->m_rc = 1;
  }
  return r;
}
O l_List_get_x21Internal___redArg(O dflt, O l, O i) {
  for (size_t k = lean_unbox(i);; k--) { if (!lean_obj_tag(l)) return dflt; if (!k) return lean_ctor_get(l, 0); l = lean_ctor_get(l, 1); }
}
O l_List_drop___redArg(O i, O l) { for (size_t k = lean_unbox(i); k && lean_obj_tag(l); k--) l = lean_ctor_get(l, 1); return l; }
O l_List_range(O n) { O r = lean_box(0); for (size_t k = lean_unbox(n); k--;) { tick(); r = cons(lean_box(k), r); } return r; }
uint8_t l_List_isEmpty___redArg(O l) { return !lean_obj_tag(l); }
uint8_t l_List_instDecidableEqNil___redArg(O l) { return !lean_obj_tag(l); }
uint8_t l_instDecidableEqList___redArg(O f, O a, O b) {
  for (;;) {
    unsigned x = lean_obj_tag(a), y = lean_obj_tag(b);
    if (!x || !y) return x == y;
    if (!lean_unbox(lean_apply_2(f, lean_ctor_get(a, 0), lean_ctor_get(b, 0)))) return 0;
    a = lean_ctor_get(a, 1); b = lean_ctor_get(b, 1);
  }
}
O l_instDecidableEqNat___boxed(O a, O b) { return lean_box(lean_nat_dec_eq(a, b)); }
uint8_t l_instDecidableEqProd___redArg(O f, O g, O a, O b) {
  return lean_unbox(lean_apply_2(f, lean_ctor_get(a, 0), lean_ctor_get(b, 0))) && lean_unbox(lean_apply_2(g, lean_ctor_get(a, 1), lean_ctor_get(b, 1)));
}
O l_List_foldl___at___00Array_appendList_spec__0___redArg(O a, O l) {
  while (lean_obj_tag(l)) { a = lean_array_push(a, lean_ctor_get(l, 0)); l = lean_ctor_get(l, 1); }
  return a;
}
O l_Fin_succ___redArg(O i) { return lean_nat_add(i, lean_box(1)); }
uint8_t l_Nat_testBit(O n, O i) { return lean_unbox(lean_nat_mod(lean_nat_shiftr(n, i), lean_box(2))); }
O l_id___boxed(O, O x) { return x; }
}

// ---------------------------------------------------------------- reports
static void biggest(O o, size_t& bits) {
  if (isbox(o)) { size_t v = (size_t)o >> 1; bits = std::max(bits, v ? size_t(64 - __builtin_clzll(v)) : 0); return; }
  if (o->m_tag == T_BIG) { mpz_t t; mpz_roinit_n(t, ((Big*)o)->d, ((Big*)o)->n); bits = std::max(bits, mpz_sizeinbase(t, 2)); return; }
  if (o->m_tag == T_RUN) { for (; !isbox(o); o = R(o)->next) { biggest(R(o)->body, bits); biggest(R(o)->count, bits); } return; }
  for (size_t i = 0; i < o->m_other; i++) biggest(objs(o)[i], bits);
}
static void show(O o, string& s, size_t cap) {
  if (s.size() > cap) return;
  if (isnum(o)) { static Z t; toz(t.z, o); if (mpz_sizeinbase(t.z, 10) > 40) { char b[40]; snprintf(b, 40, "~10^%zu", mpz_sizeinbase(t.z, 10) - 1); s += b; } else { char* c = mpz_get_str(nullptr, 10, t.z); s += c; free(c); } return; }
  if (o->m_tag == T_RUN) {
    s += "[";
    for (; !isbox(o) && s.size() <= cap; o = R(o)->next) {
      show(R(o)->body, s, cap); if (R(o)->count != lean_box(1)) { s += "^"; show(R(o)->count, s, cap); }
      if (!isbox(R(o)->next)) s += " ";
    }
    s += isbox(o) ? "]" : "...]"; return;
  }
  s += std::to_string(o->m_tag) + "("; size_t w = o->m_cs_sz / 8 - 1;
  for (size_t i = o->m_other; i < w; i++) { char b[32]; snprintf(b, 32, "#%zx ", (size_t)objs(o)[i]); s += b; }
  for (size_t i = 0; i < o->m_other; i++) { if (i) s += ", "; show(objs(o)[i], s, cap); }
  s += ")";
}
// every object of a state in order, with the stacks written out: what check.py compares with Lean's own run
static bool expand(O o, string& s, size_t cap) {
  for (;;) {
    if (s.size() > cap) return false;
    if (isnum(o)) { if (!isbox(o)) return false; s += std::to_string((size_t)o >> 1) + " "; return true; }
    if (constfun(o)) { s += "? "; return true; }
    if (o->m_tag == T_RUN) {
      o = open(o); s += "(" + std::to_string(o->m_other) + " ";
      if (!expand(R(o)->body, s, cap)) return false;
      o = less1(o); continue;
    }
    s += "(" + std::to_string(o->m_tag) + " "; size_t w = o->m_cs_sz / 8 - 1;
    for (size_t i = 0; i < o->m_other; i++) if (!expand(objs(o)[i], s, cap)) return false;
    for (size_t i = o->m_other; i < w; i++) s += "#" + std::to_string((size_t)objs(o)[i]) + " ";
    return true;
  }
}
// the same state? (the same list can be folded into blocks in more than one way)
static bool sameflat(O a, O b) {
  if (a == b) return true;
  if (isnum(a) || isnum(b)) return isnum(a) && isnum(b) && !cmpv(a, b);
  if (a->m_tag != b->m_tag || a->m_other != b->m_other || a->m_cs_sz != b->m_cs_sz) { if (a->m_tag != T_RUN || b->m_tag != T_RUN) return false; }
  if (a->m_tag == T_RUN) {
    while (!isbox(a) && !isbox(b)) {
      if (a == b) return true;
      if (eqcell(a, b)) { a = R(a)->next; b = R(b)->next; continue; }
      a = open(a); b = open(b);
      if (a->m_other != b->m_other || !sameflat(R(a)->body, R(b)->body)) return false;
      O x = R(a)->count, y = R(b)->count; int c = cmpv(x, y);
      O p = R(a)->next, q = R(b)->next;
      if (c > 0) p = fresh(a, lean_nat_sub(x, y), p);
      if (c < 0) q = fresh(b, lean_nat_sub(y, x), q);
      a = p; b = q;
    }
    return a == b;
  }
  size_t n = a->m_other, w = a->m_cs_sz / 8 - 1;
  for (size_t i = 0; i < n; i++) if (!sameflat(objs(a)[i], objs(b)[i])) return false;
  for (size_t i = n; i < w; i++) if (objs(a)[i] != objs(b)[i]) return false;
  return true;
}
static string formstr(const Form& f) {
  string s; for (auto& p : f.t) s += (p.second < 0 ? " - " : s.empty() ? "" : " + ") + (std::abs(p.second) == 1 ? string() : std::to_string(std::abs(p.second)) + " ") + "y" + std::to_string(p.first);
  if (f.c || s.empty()) s += (f.c < 0 ? " - " : s.empty() ? "" : " + ") + std::to_string(std::abs(f.c));
  return s;
}
static void showrule(const Rule& r, int id, FILE* f) {
  fprintf(f, "RULE %d level %d, %ld single steps and %zu parts, window", id, r.level, (long)r.plain, r.ops.size());
  for (size_t i = 0; i < r.w.depth.size(); i++) fprintf(f, " %d%s", r.w.depth[i], r.w.end[i] ? "|" : "");
  fprintf(f, "\n  shape");
  for (i64 v : r.w.sig) fprintf(f, " %ld", (long)v);
  fprintf(f, "\n  map  ");
  for (size_t j = 0; j < r.m.size(); j++) {
    if (r.pinned[j]) fprintf(f, " x%zu=%ld;", j, (long)(r.pin[j] * r.m[j] + r.r[j]));
    else { if (r.m[j] > 1) fprintf(f, " (x%zu=%ld y%zu+%ld)", j, (long)r.m[j], j, (long)r.r[j]); fprintf(f, " y%zu -> %s;", j, formstr(r.out[j]).c_str()); }
  }
  fprintf(f, "\n  while");
  for (auto& c : r.ge) fprintf(f, " %s >= 0;", formstr(c.f).c_str());
  for (auto& c : r.eq) fprintf(f, " %s = 0;", formstr(c.f).c_str());
  fprintf(f, "\n");
}

// ---------------------------------------------------------------- the run
struct Hist { u64 h; i64 t1, t0; };
static double log10z(mpz_srcptr z) { if (!mpz_sgn(z)) return 0; long e; double d = mpz_get_d_2exp(&e, z); return log10(d) + e * log10(2.0); }

static O alive; static sigjmp_buf late;               // a single move can take for ever: then report the state before it
static void on_alarm(int) { siglongjmp(late, 1); }

static void printstate(O s, const Z& steps) {            // for check.py
  string x; if (expand(s, x, 20000)) gmp_printf("AT %Zd %s\n", steps.z, x.c_str());
}
int run_main(int argc, char** argv) {
  double secs = 10; i64 kmax = 400; bool verbose = false, norules = false; i64 checks = 0, checkmax = 200000; vector<i64> dump; i64 dumpjumps = 0, dumpsteps = INT64_MAX, dumpmove = -1; string rulefile;
  for (int i = 1; i < argc; i++) {
    string a = argv[i]; auto next = [&] { return i + 1 < argc ? argv[++i] : (char*)"0"; };
    if (a == "--seconds") secs = atof(next()); else if (a == "--block") BMAX = std::min(7, atoi(next())); else if (a == "--lit") LIT[0] = atoll(next());
    else if (a == "--cycle") kmax = atoll(next()); else if (a == "--verbose") verbose = true; else if (a == "--plain") norules = true;
    else if (a == "--no-multiply") usegeneral = false; else if (a == "--check") checks = atoll(next()); else if (a == "--check-steps") checkmax = atoll(next());
    else if (a == "--dump-jumps") dumpjumps = atoll(next()); else if (a == "--dump-steps") dumpsteps = atoll(next()); else if (a == "--rules") rulefile = next();
    else if (a == "--dump-move") dumpmove = atoll(next());
    else if (a == "--show-failures") debugfail = atoll(next()); else if (a == "--bits") BITCAP = size_t(1) << atoi(next());
    else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
  }
  area[0] = (char*)mmap(nullptr, 2 * AREA, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); area[1] = area[0] + AREA;
  permp = (char*)mmap(nullptr, size_t(1) << 32, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  hp = area[0]; hlim = hp + gcat + STEPMAX;
  O s; string end = "ran"; Z steps, t; bool exact = true; i64 moves = 0, jumps = 0, checked = 0, skipped = 0, proved = 0, bad = 0;
  const size_t HN = 1 << 18; vector<Hist> hist[3]; for (auto& h : hist) h.assign(HN, Hist{0, -1, -1}); std::unordered_map<u64, std::pair<int, i64>> failed;
  double t0 = now(), tcheck = 0, tproof = 0; double maxjump = 0; O s_ok = nullptr; double caplog = 0;
  { char* h = hp; hp = permp; hlim = permp + (size_t(1) << 28); dm_init(); s = dm_start(); permp = hp; hp = h; hlim = hp + gcat + STEPMAX; }
  static i64 mv, jp; static double mj;
  if (sigsetjmp(late, 1)) {
    s = alive; sym = false; hp = area[cur]; end = "one move takes too long"; moves = mv; jumps = jp; maxjump = mj;
    hp = area[1 - cur]; hlim = hp + AREA;                // the report must not write over the state
  } else try {
    signal(SIGALRM, on_alarm); alarm(unsigned(secs * 1.5) + 5 + (checks ? 90 : 0));
    s = normroot(s, 1);
    for (;; moves++) {
      alive = s; mv = moves; jp = jumps; mj = maxjump;
      if ((moves & 7) == 0 && now() - t0 - tcheck > secs) break;
      if (hp > area[cur] + gcat) alive = s = collect(s);
      ticks = 0;
      if (moves == dumpmove) { printstate(s, steps); break; }
      Match m; int id = norules ? -1 : find_rule(s, m);
      if (id >= 0) {
        Rule& r = *rules[id]; Z c; bool ex = true;
        O n = apply(r, s, m); r.used++; jumps++;
        cost(r, m.y, m.n, c, ex); maxjump = std::max(maxjump, log10z(m.n.z));
        if ((jumps <= checks || (checks && r.used <= 3)) && ex && tcheck < 60) {   // repeat the jump with single steps
          if (mpz_cmp_si(c.z, checkmax) <= 0) {
            double tc = now(); i64 k = mpz_get_si(c.z); O p = s; char* lim = hlim; hlim = area[cur] + AREA; bool room = true;
            for (i64 i = 0; i < k && p; i++) { ticks = 0; p = plain_step(p); if (hp > area[cur] + AREA - 2 * STEPMAX) { room = false; break; } }
            if (!room) skipped++;
            else if (!p || !sameflat(p, n)) { bad++; string x, y; show(p ? p : lean_box(0), x, 600); show(n, y, 600); printf("MISMATCH rule %d after %ld steps\n  plain %s\n  jump  %s\n", id, (long)k, x.c_str(), y.c_str()); showrule(r, id, stdout); }
            else checked++;
            hlim = std::max(lim, std::min(hp + STEPMAX, area[cur] + AREA)); tcheck += now() - tc;
          } else skipped++;
        }
        mpz_add(steps.z, steps.z, c.z); exact &= ex; s = n; if (dumpjumps && jumps > dumpjumps) break;
        if (jumps <= dumpjumps) { if (!exact || mpz_cmp_si(steps.z, dumpsteps) > 0) break; printstate(s, steps); }
      } else {
        O n = plain_step(s);
        if (!n) { end = "stopped"; break; }
        s = n; mpz_add_ui(steps.z, steps.z, 1);
      }
      if (norules) continue;
      i64 at = moves + 1; bool good = false;
      for (int w = 0; w < 3 && !good; w++) {            // small numbers count as lengths, as modes, the first one too
        u64 h = roothash(s, w & 1, w < 2); Hist& e = hist[w][h & (HN - 1)];
        if (e.h != h) { e = {h, at, -1}; continue; }
        i64 k = at - e.t1; bool twice = e.t0 >= 0 && e.t1 - e.t0 == k; e.t0 = e.t1; e.t1 = at;
        if (k > kmax || !(twice || k <= 3)) continue;
        auto& fl = failed[mix(h, k)];
        if (fl.first && at < fl.second) continue;
        // proofs may take a quarter of the time
        double tp = now(); if (tproof > 0.02 + 0.25 * (tp - t0 - tcheck)) { e.t1 = e.t0; e.t0 = -1; continue; }
        auto r = prove(s, k, 4 * kmax); tproof += now() - tp;
        if (r) {
          Match mm; bool one = try_rule(*r, s, mm);
          if (mm.endless) { end = "never halts"; printf("ENDLESS\n"); showrule(*r, -1, stdout); break; }
          rules.push_back(std::move(r)); int nid = rules.size() - 1;
          if (one && mpz_cmp_ui(mm.n.z, 1) > 0) {
            bucket[bucketkey(s, rules[nid]->pinned.empty() || rules[nid]->pinned[0])].push_back(nid); proved++; good = true;
            if (verbose) showrule(*rules[nid], nid, stdout);
          } else rules.pop_back(), whynot["only one round"]++;
        }
        if (!good) { fl.first = std::min(fl.first + 1, 40); fl.second = at + (i64(1) << fl.first) * std::max<i64>(k, 4); if (failed.size() > 1000000) failed.clear(); }
      }
      if (end == "never halts") break;
      if (proved && (moves & 0xfff) == 0) for (auto& b : bucket) {   // drop rules that never apply
        for (int i : b.second) if (rules[i]->tried > 100000 && !rules[i]->used) rules[i]->dead = true;
        b.second.erase(std::remove_if(b.second.begin(), b.second.end(), [](int i) { return rules[i]->dead; }), b.second.end());
      }
    }
  } catch (Blow& b) { end = "stuck: " + b.why; }
  catch (Cap& c) { end = "number too large"; caplog = c.log2n; }
  alarm(0);
  size_t bits = 0; biggest(s, bits); string st; show(s, st, 1500);
  if (verbose) for (auto& w : whynot) printf("NOT PROVED %lu: %s\n", (unsigned long)w.second, w.first.c_str());
  if (!rulefile.empty()) { FILE* f = fopen(rulefile.c_str(), "w"); for (size_t i = 0; i < rules.size(); i++) if (rules[i]->used) { showrule(*rules[i], i, f); fprintf(f, "  used %lu\n", (unsigned long)rules[i]->used); } fclose(f); }
  int lev = 0, usedrules = 0; for (auto& r : rules) if (r->used) { lev = std::max(lev, r->level); usedrules++; }
  printf("STATE %s\n", st.c_str());
  printf("RESULT {\"end\": \"%s\", \"seconds\": %.1f, \"moves\": %ld, \"jumps\": %ld, \"rules\": %d, \"level\": %d, \"log10_macro\": %.2f, \"macro_exact\": %s, "
         "\"digits\": %zu, \"max_jump_log10\": %.2f, \"checked\": %ld, \"check_too_long\": %ld, \"bad\": %ld, \"cap_log2_rounds\": %.1f}\n",
         end.c_str(), now() - t0 - tcheck, (long)moves, (long)jumps, usedrules, lev, log10z(steps.z), exact ? "true" : "false",
         size_t(bits * 0.30103) + 1, maxjump, (long)checked, (long)skipped, (long)bad, caplog);
  return bad ? 1 : 0;
}
int main(int argc, char** argv) {
  rlimit l; getrlimit(RLIMIT_STACK, &l);
  if (l.rlim_cur != RLIM_INFINITY && l.rlim_cur < (rlim_t(1) << 32) && !getenv("JUMP_STACK")) {
    l.rlim_cur = l.rlim_max == RLIM_INFINITY ? (rlim_t(1) << 32) : l.rlim_max; setrlimit(RLIMIT_STACK, &l); setenv("JUMP_STACK", "1", 1); execv("/proc/self/exe", argv);
  }
  return run_main(argc, argv);
}
