// The class search of c2classes.cpp with every step taken from the proved rule table (rules.py, rules.inc).
// Nothing of the list model is coded here: a step looks up the first rule whose left side matches the state and
// builds its right side.  A rule that applies twice in a row with the same shape (a bounce) is repeated as often as
// its left side keeps matching, by the induction of rules.jump, and the last application is done for real and
// compared.  Block lengths are c0 + c1 t for a class n = r + 2^d t (t >= 1); a test that depends on t splits the class.
//   c2rules K D0 PART NPARTS      as c2classes (same work units, same counts and digest when the splits agree)
//   c2rules K list                print every decided class down to depth K
//   c2rules f N0 N1               n and f(n) for single numbers, one per line (HALT, NORULE)
// Build: python3 rules.py emit > rules.inc && g++ -std=c++17 -O3 -march=native -w -o c2rules c2rules.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <unistd.h>
typedef long long I; typedef long long ll;            // all numbers stay below 2^62 for K <= 58 (checked with -ftrapv)
struct Split {};
struct T { I c0, c1; };                               // a block c0 + c1 t, or a marker (c1 = 0, c0 < 0)
struct V {                                            // a short list of tokens, stored in place
    enum { CAP = 40 }; T a[CAP]; int n;
    V() : n(0) {}
    V(const V &o) : n(o.n) { memcpy(a, o.a, n * sizeof(T)); }
    V &operator=(const V &o) { n = o.n; memcpy(a, o.a, n * sizeof(T)); return *this; }
    size_t size() const { return n; } bool empty() const { return !n; }
    T &operator[](size_t i) { return a[i]; } const T &operator[](size_t i) const { return a[i]; }
    T &back() { return a[n-1]; } const T &back() const { return a[n-1]; }
    void pop_back() { n--; } void clear() { n = 0; } void resize(size_t k) { n = (int)k; }
    void push_back(const T &x) { if (n >= CAP) throw Split(); a[n++] = x; }
};
enum { BAR = -1, Y = -2, X = -3 };
enum { EV2, P, W, SW, MG, BL, HALT, UNKNOWN };
struct Pat { int v; ll c; };                          // v >= 0: variable + c;  -1: the number c;  -2: the marker c
struct Out { ll c; int v1, v2; };                     // c + variables v1, v2 (-1: none);  v1 = -2: the marker c
struct Rule { const char *name; int lk; Pat L[4]; int nL; int lw; Pat K, m; Pat R[4]; int nR; int rw;
              int rk; Out oL[4]; int noL; Out oK, om; Out oR[5]; int noR; ll lb[4]; };
#include "rules.inc"
static const int NR = sizeof RULES / sizeof RULES[0];
static T num(I c) { T x = {c, 0}; return x; }
static bool isblk(const T &x) { return !(x.c1 == 0 && x.c0 < 0); }
static T addi(const T &a, ll i) { T x = {a.c0 + i, a.c1}; return x; }
static bool same(const T &a, const T &b) { return a.c0 == b.c0 && a.c1 == b.c1; }
static bool eqi(const T &a, ll v) { if (a.c1 == 0) return a.c0 == v; if (a.c1 < 0) throw Split(); if (v < a.c0 + a.c1) return false; throw Split(); }
static bool lti(const T &a, ll v) { if (a.c1 == 0) return a.c0 < v; if (a.c1 < 0) throw Split(); if (a.c0 + a.c1 >= v) return false; throw Split(); }
struct S { int kind; V L, R; T K, m; };               // EV2 and B keep their list in R
// normal form: empty blocks dropped, neighbouring blocks joined, K takes the block that ends L (pinch and walk)
static void tidy(V &x) {
    size_t n = 0;
    for (size_t i = 0; i < x.size(); i++) {
        if (isblk(x[i])) { if (eqi(x[i], 0)) continue; if (n && isblk(x[n-1])) { x[n-1].c0 += x[i].c0; x[n-1].c1 += x[i].c1; continue; } }
        x[n++] = x[i];
    }
    x.resize(n);
}
static void norm(S &s) {
    tidy(s.L); tidy(s.R);
    if ((s.kind == P || s.kind == W) && !s.L.empty() && isblk(s.L.back())) { s.K.c0 += s.L.back().c0; s.K.c1 += s.L.back().c1; s.L.pop_back(); }
}
static bool eqS(const S &a, const S &b) {
    if (a.kind != b.kind || a.L.size() != b.L.size() || a.R.size() != b.R.size() || !same(a.K, b.K) || !same(a.m, b.m)) return false;
    for (size_t i = 0; i < a.L.size(); i++) if (!same(a.L[i], b.L[i])) return false;
    for (size_t i = 0; i < a.R.size(); i++) if (!same(a.R[i], b.R[i])) return false;
    return true;
}
// thresholds of the last match: for each number of the state, the least value with which the rule still matches
// (FIXED: it must stay as it is; FREE: behind a wall)
static const ll FIXED = -(1LL << 62), FREE = -(1LL << 62) + 1;
struct Thr { ll L[40], R[40], K, m; };
static inline __attribute__((always_inline)) bool numm(const Rule &r, const Pat &p, const T &x, T *env, ll *thr) {
    if (p.v == -1) { if (!eqi(x, p.c)) return false; if (thr) *thr = FIXED; return true; }
    T val = addi(x, -p.c); if (lti(val, r.lb[p.v])) return false;
    env[p.v] = val; if (thr) *thr = p.c + r.lb[p.v]; return true;
}
// match the pattern tokens of rule RI from number J on (D = -1: the left side, read from the head outwards; 1: the
// right side) with the tokens x[0], x[D], x[2 D], ... (nx of them; all of them unless there is a wall); *used = tokens
// taken.  The rule is a template argument, so the compiler turns every rule into its own code.
template <int RI, int D, int J> static inline bool seq(const T *x, int nx, T *env, ll *thr, int *used, int at) {
    constexpr const Rule &r = RULES[RI];
    if constexpr (J == (D < 0 ? r.nL : r.nR)) { if (!(D < 0 ? r.lw : r.rw) && nx) return false; *used = at; return true; }
    else {
        constexpr Pat p = D < 0 ? r.L[r.nL - 1 - J] : r.R[J];
        if constexpr (p.v == -2) { if (nx && x->c1 == 0 && x->c0 == p.c) return seq<RI, D, J + 1>(x + D, nx - 1, env, thr, used, at + 1); return false; }
        else {
            if (nx && isblk(*x)) { if (numm(r, p, *x, env, thr + at) && seq<RI, D, J + 1>(x + D, nx - 1, env, thr, used, at + 1)) return true; }
            if (!numm(r, p, num(0), env, 0)) return false;                 // an empty block is no token at all
            return seq<RI, D, J + 1>(x, nx, env, thr, used, at);
        }
    }
}
static inline __attribute__((always_inline)) T outv(const Out &o, const T *env) {
    T x = num(o.c); if (o.v1 == -2) return x;
    if (o.v1 >= 0) { x.c0 += env[o.v1].c0; x.c1 += env[o.v1].c1; }
    if (o.v2 >= 0) { x.c0 += env[o.v2].c0; x.c1 += env[o.v2].c1; }
    return x;
}
// the state after the rule r, or false if its left side does not match s; th gets the thresholds
template <int RI> static bool apply(const S &s, S &t, Thr *th) {
    constexpr const Rule &r = RULES[RI];
    // quick refusals: a marker next to the head, or an end of the tape, that is not there
    if (r.nL) { const Pat &p = r.L[r.nL-1]; if (p.v == -2 && !(s.L.n && s.L.a[s.L.n-1].c1 == 0 && s.L.a[s.L.n-1].c0 == p.c)) return false; }
    else if (!r.lw && s.L.n) return false;
    if (r.nR) { const Pat &p = r.R[0]; if (p.v == -2 && !(s.R.n && s.R.a[0].c1 == 0 && s.R.a[0].c0 == p.c)) return false; }
    else if (!r.rw && s.R.n) return false;
    T env[4]; Thr loc; const bool want = th != 0; if (!th) th = &loc;
    if (!numm(r, r.K, s.K, env, &th->K) || !numm(r, r.m, s.m, env, &th->m)) return false;
    int nl = (int)s.L.size(), nr = (int)s.R.size(), ul, ur; ll tl[40];
    if (!seq<RI, -1, 0>(nl ? &s.L[nl-1] : 0, nl, env, tl, &ul, 0)) return false;
    if (!seq<RI, 1, 0>(nr ? &s.R[0] : 0, nr, env, th->R, &ur, 0)) return false;
    if (want) for (int i = 0; i < nl; i++) th->L[i] = i < nl - ul ? FREE : tl[nl - 1 - i];
    if (want) for (int i = ur; i < nr; i++) th->R[i] = FREE;
    t.kind = r.rk; t.L.clear(); t.R.clear(); t.K = t.m = num(0);
    if (r.rk == HALT) return true;
    for (int i = 0; i < nl - ul; i++) t.L.push_back(s.L[i]);
    for (int i = 0; i < r.noL; i++) t.L.push_back(outv(r.oL[i], env));
    for (int i = 0; i < r.noR; i++) t.R.push_back(outv(r.oR[i], env));
    for (int i = ur; i < nr; i++) t.R.push_back(s.R[i]);
    t.K = outv(r.oK, env); t.m = outv(r.om, env);
    norm(t); return true;
}
// J = the largest j >= 0 with x + j d >= thr for the decreasing numbers; one number at a time
struct Jmin { bool any; T J; };
static bool slot(const T &a, const T &b, ll thr, Jmin &jm) {            // false: no jump possible
    if (!isblk(a) || !isblk(b)) return same(a, b);
    if (a.c1 != b.c1) return false;
    I d = b.c0 - a.c0; if (d == 0) return true;
    if (thr == FREE) return false;
    if (thr == FIXED) { T z = num(0); if (jm.any && !same(jm.J, z)) { if (jm.J.c1) throw Split(); } jm.any = true; jm.J = z; return true; }
    if (d > 0) return true;
    I q = -d; T x = addi(a, -thr);
    if (x.c1 % q) throw Split();
    I c0 = x.c0 >= 0 ? x.c0 / q : -((-x.c0 + q - 1) / q); T J = {c0, x.c1 / q};
    if (!jm.any) { jm.any = true; jm.J = J; return true; }
    if (J.c1 == jm.J.c1) { if (J.c0 < jm.J.c0) jm.J = J; return true; }
    throw Split();
}
static T mul(const T &a, const T &b, const T &J, int k) {               // a + (J + k) (b - a), numbers only
    if (!isblk(a)) return a;
    I d = b.c0 - a.c0; T x = {a.c0 + (J.c0 + k) * d, a.c1 + J.c1 * d}; return x;
}
static S shifted(const S &t, const S &u, const T &J, int k) {
    S v = t; v.K = mul(t.K, u.K, J, k); v.m = mul(t.m, u.m, J, k);
    for (size_t i = 0; i < t.L.size(); i++) v.L[i] = mul(t.L[i], u.L[i], J, k);
    for (size_t i = 0; i < t.R.size(); i++) v.R[i] = mul(t.R[i], u.R[i], J, k);
    return v;
}
static S mk(int kind) { S s; s.kind = kind; s.K = s.m = num(0); return s; }
// one rule, repeated as often as it applies; w is the state after it, false if the rule RI does not match s
template <int RI> static bool once(const S &s, S &w) {
    constexpr const Rule &r = RULES[RI];
    if constexpr (r.rk != r.lk) return apply<RI>(s, w, 0);
    else {
        S t, u, v; if (!apply<RI>(s, t, 0)) return false;
        Thr th;
        if (!apply<RI>(t, u, &th) || u.L.size() != t.L.size() || u.R.size() != t.R.size()) { w = t; return true; }
        Jmin jm; jm.any = false; bool ok = slot(t.K, u.K, th.K, jm) && slot(t.m, u.m, th.m, jm);
        for (size_t k = 0; ok && k < t.L.size(); k++) ok = slot(t.L[k], u.L[k], th.L[k], jm);
        for (size_t k = 0; ok && k < t.R.size(); k++) ok = slot(t.R[k], u.R[k], th.R[k], jm);
        if (!ok) { w = t; return true; }
        if (!jm.any) { w = mk(UNKNOWN); return true; }                      // the rule would apply for ever
        v = shifted(t, u, jm.J, 0); w = shifted(t, u, jm.J, 1);
        S chk; if (!apply<RI>(v, chk, 0) || !eqS(chk, w)) w = mk(UNKNOWN);
        return true;
    }
}
template <int KIND, int RI> static inline bool tryall(const S &s, S &w) {
    if constexpr (RI == NR) return false;
    else { if constexpr (RULES[RI].lk == KIND) if (once<RI>(s, w)) return true; return tryall<KIND, RI + 1>(s, w); }
}
static S step(const S &s) {
    S w; bool ok = false;
    switch (s.kind) {
        case EV2: ok = tryall<EV2, 0>(s, w); break;  case P: ok = tryall<P, 0>(s, w); break;  case W: ok = tryall<W, 0>(s, w); break;
        case SW: ok = tryall<SW, 0>(s, w); break;    case MG: ok = tryall<MG, 0>(s, w); break; case BL: ok = tryall<BL, 0>(s, w); break;
    }
    if (!ok) return mk(UNKNOWN);
    return w;
}
static S start(T n1) { S s = mk(EV2); s.R.push_back(n1); norm(s); return s; }
// Run on from the state s of the class n = r + c1 t (c1 = 0: the number r).  Returns j >= 1 with f(n) = n + 3j,
// -1 split (the state before the rule that needs the split is left in *stuck), -2 halt, -3 no rule, -4 step limit,
// -5 not of the form n + 3j.
static ll run(S s, I r, I c1, S *stuck) {
    S before;
    try {
        for (int i = 0; i < 4000000; i++) {
            before = s; s = step(s);
            if (s.kind == HALT) return -2;
            if (s.kind == UNKNOWN) return -3;
            if (s.kind == EV2 && s.R.size() == 1) {
                I dl = s.R[0].c0 + 1 - r;
                if (s.R[0].c1 != c1 || dl <= 0 || dl % 3) return -5;
                return (ll)(dl / 3);
            }
        }
    } catch (Split &) { if (stuck) *stuck = before; return -1; }
    return -4;
}
// t = 2 t' + bit (how = 0, 1), or t = 1 (how = 2), in every block of a state
static void sub1(T &x, int how) { if (how) x.c0 += x.c1; x.c1 = how == 2 ? 0 : 2 * x.c1; }
static S subst(S s, int how) {
    for (size_t i = 0; i < s.L.size(); i++) sub1(s.L[i], how);
    for (size_t i = 0; i < s.R.size(); i++) sub1(s.R[i], how);
    sub1(s.K, how); sub1(s.m, how); return s;
}
struct St { int K, D0, part, nparts; ll unit, nunits, classes, direct, bad, maxj; ll dec[64], und[64]; unsigned long long dig; char maxat[64], badinfo[200]; };
static St t; static int K; static bool listing;
static void str(I v, char *o) { char b[48]; int i = 0; if (v == 0) b[i++] = '0'; while (v > 0) { b[i++] = '0' + (int)(v % 10); v /= 10; } while (i) *o++ = b[--i]; *o = 0; }
static void bad(const char *what, I r, int d, ll code) {
    t.bad++; char rs[48]; str(r, rs);
    if (!t.badinfo[0]) snprintf(t.badinfo, sizeof t.badinfo, "%s r=%s d=%d %s", what, rs, d, code == -2 ? "HALT" : code == -3 ? "NO-RULE" : code == -4 ? "STEP-LIMIT" : "NOT-N+3J");
    printf("STOP %s r=%s d=%d code=%lld\n", what, rs, d, code); fflush(stdout);
}
static void note(I r, int d, ll j, int tag) {
    if (j > t.maxj) { t.maxj = j; char rs[48]; str(r, rs); snprintf(t.maxat, sizeof t.maxat, "%s%s/2^%d", tag ? "n=" : "", rs, d); }
    t.dig = (t.dig ^ (unsigned long long)(r & 0xffffffffffffffffULL) ^ ((unsigned long long)d << 56) ^ (unsigned long long)(j * 1000003 + tag)) * 1099511628211ULL;
}
// The class r mod 2^d, in the state s that all its members have reached: decide it, or run n = r + 2^d and go
// down.  The two halves and the number n go on from the state where the class got stuck, so nothing is run twice.
// Collects the classes undecided at depth stop.
struct Unit { S s; I r; };
static void dfs(const S &s, I r, int d, int stop, std::vector<Unit> *out) {
    S stuck; ll j = run(s, r, (I)1 << d, &stuck); t.classes++;
    if (j >= 1) { t.dec[d]++; note(r, d, j, 0); if (listing) { char rs[48]; str(r, rs); printf("n = %s mod 2^%d, n >= 2^%d: f(n) = n + %lld\n", rs, d, d, 3 * j); } return; }
    if (j != -1) { bad("class", r, d, j); return; }
    t.und[d]++;
    I n = r + ((I)1 << d); ll jn = run(subst(stuck, 2), n, 0, 0); t.direct++;
    if (jn >= 1) note(n, d, jn, 1); else bad("number", n, d, jn);
    if (d + 1 >= K) return;
    if (d + 1 == stop) { Unit u; u.s = subst(stuck, 0); u.r = r; out->push_back(u); u.s = subst(stuck, 1); u.r = n; out->push_back(u); return; }
    dfs(subst(stuck, 0), r, d + 1, stop, out); dfs(subst(stuck, 1), n, d + 1, stop, out);
}
static void roots(int stop, std::vector<Unit> *out) {
    for (int r = 0; r < 2; r++) { T n0 = {r - 1, 2}; dfs(start(n0), r, 1, stop, out); }
}
static const char *dir;
static void save(bool done) {
    char tmp[4096], fin[4096]; snprintf(tmp, sizeof tmp, "%s/state.txt.tmp", dir); snprintf(fin, sizeof fin, "%s/state.txt", dir);
    FILE *f = fopen(tmp, "w"); if (!f) { perror("checkpoint"); exit(1); }
    fprintf(f, "classes %d %d %d %d %lld %lld %lld %lld %lld %lld %016llx\n", t.K, t.D0, t.part, t.nparts, t.unit, t.nunits, t.classes, t.direct, t.bad, t.maxj, t.dig);
    for (int j = 0; j < 64; j++) fprintf(f, "%lld%c", t.dec[j], j == 63 ? '\n' : ' ');
    for (int j = 0; j < 64; j++) fprintf(f, "%lld%c", t.und[j], j == 63 ? '\n' : ' ');
    fprintf(f, "%s\n%s\n", t.maxat[0] ? t.maxat : "-", t.badinfo[0] ? t.badinfo : "-");
    fflush(f); fsync(fileno(f)); fclose(f); if (rename(tmp, fin)) { perror("rename"); exit(1); }
    snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", dir); snprintf(fin, sizeof fin, "%s/PROGRESS", dir);
    f = fopen(tmp, "w");
    if (f) { fprintf(f, "classes K=%d part %d/%d unit=%lld/%lld classes=%lld direct=%lld stops=%lld maxj=%lld at %s dig=%016llx%s%s%s\n", t.K, t.part, t.nparts, t.unit, t.nunits,
                     t.classes, t.direct, t.bad, t.maxj, t.maxat, t.dig, t.badinfo[0] ? " FIRST STOP: " : "", t.badinfo, done ? " DONE" : ""); fclose(f); rename(tmp, fin); }
}
static bool load() {
    char fin[4096]; snprintf(fin, sizeof fin, "%s/state.txt", dir); FILE *f = fopen(fin, "r"); if (!f) return false;
    char mode[16];
    bool ok = fscanf(f, "%15s %d %d %d %d %lld %lld %lld %lld %lld %lld %llx", mode, &t.K, &t.D0, &t.part, &t.nparts, &t.unit, &t.nunits, &t.classes, &t.direct, &t.bad, &t.maxj, &t.dig) == 12;
    for (int j = 0; ok && j < 64; j++) ok = fscanf(f, "%lld", &t.dec[j]) == 1;
    for (int j = 0; ok && j < 64; j++) ok = fscanf(f, "%lld", &t.und[j]) == 1;
    if (ok) ok = fscanf(f, " %63[^\n] %199[^\n]", t.maxat, t.badinfo) == 2;
    if (ok && strcmp(t.maxat, "-") == 0) t.maxat[0] = 0;
    if (ok && strcmp(t.badinfo, "-") == 0) t.badinfo[0] = 0;
    fclose(f); if (!ok) { fprintf(stderr, "bad checkpoint\n"); exit(1); } return true;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: c2rules K D0 PART NPARTS | c2rules K list\n"); return 2; }
    if (strcmp(argv[1], "f") == 0 && argc >= 4) {
        for (ll n = atoll(argv[2]); n <= atoll(argv[3]); n++) {
            ll j = run(start(num(n - 1)), n, 0, 0);
            if (j >= 1) printf("%lld %lld\n", n, n + 3 * j); else printf("%lld %s\n", n, j == -2 ? "HALT" : "NORULE");
        }
        return 0;
    }
    K = atoi(argv[1]); if (K < 2 || K > 58) { fprintf(stderr, "K from 2 to 58\n"); return 2; }
    memset(&t, 0, sizeof t); t.dig = 1469598103934665603ULL;
    if (strcmp(argv[2], "list") == 0) {
        listing = true; roots(0, 0);
        for (int d = 1; d < K; d++) printf("depth %d: %lld decided, %lld split\n", d, t.dec[d], t.und[d]);
        printf("FINAL K=%d classes=%lld direct=%lld stops=%lld maxj=%lld at %s dig=%016llx\n", K, t.classes, t.direct, t.bad, t.maxj, t.maxat, t.dig); return 0;
    }
    if (argc < 5) { fprintf(stderr, "usage: c2rules K D0 PART NPARTS\n"); return 2; }
    int D0 = atoi(argv[2]), part = atoi(argv[3]), nparts = atoi(argv[4]);
    dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
    St top; std::vector<Unit> units; roots(D0, &units); top = t;      // the classes above D0
    memset(&t, 0, sizeof t); t.dig = 1469598103934665603ULL;
    if (load()) { if (t.K != K || t.D0 != D0 || t.part != part || t.nparts != nparts) { fprintf(stderr, "checkpoint is for other arguments\n"); return 1; } }
    else { if (part == 0) t = top; t.K = K; t.D0 = D0; t.part = part; t.nparts = nparts; t.unit = 0; }
    t.nunits = (ll)units.size();
    time_t last = time(0);
    for (; t.unit < t.nunits; ) {
        if (t.unit % nparts == part) dfs(units[t.unit].s, units[t.unit].r, D0, 0, 0);
        t.unit++;
        if (time(0) - last >= 120) { save(false); last = time(0); }
    }
    save(true);
    printf("FINAL K=%d part %d/%d classes=%lld direct=%lld stops=%lld maxj=%lld at %s dig=%016llx %s\n", K, part, nparts, t.classes, t.direct, t.bad, t.maxj, t.maxat, t.dig, t.badinfo);
    for (int d = 1; d < K; d++) printf("depth %d: %lld decided, %lld split\n", d, t.dec[d], t.und[d]);
    return 0;
}
