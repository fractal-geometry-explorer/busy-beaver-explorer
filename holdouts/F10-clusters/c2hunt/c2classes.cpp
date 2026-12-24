// Every single tape below 2^K of 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA--- returns: a search over residue classes.
// The rules of the list model (model.py, c2model.cpp) are run on a whole class n = r + 2^d t, t >= 1, with every
// block length kept as c0 + c1 t (classes.py does the same in Python).  If the class reaches a single tape it gives
// f(n) = n + 3j for all its members.  If a rule needs a parity or a comparison that depends on t, the class is
// split into r and r + 2^d modulo 2^(d+1), and its smallest member n = r + 2^d is run as a number.  Every n with
// 2 <= n < 2^K is then either in a decided class or run directly.
//   c2classes K D0 PART NPARTS    work units are the classes still undecided at depth D0; this run takes the units
//                                 with index = PART mod NPARTS (PART 0 also counts the classes above D0)
//   c2classes K list              print every decided class down to depth K (small K)
// Follows the longrun checkpoint contract (state in $LR_CKPT/state.txt, default directory .).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <unistd.h>
typedef __int128 I; typedef long long ll;
struct Split {};
struct T { I c0, c1; };                               // a block c0 + c1 t, or a marker (c1 = 0, c0 < 0)
typedef std::vector<T> V;
enum { BAR = -1, Y = -2, X = -3 };
enum { EV2, P, W, HALT, UNKNOWN };
static T num(I c) { T x = {c, 0}; return x; }
static bool isblk(const T &x) { return !(x.c1 == 0 && x.c0 < 0); }
static bool is(const T &x, int mk) { return x.c1 == 0 && x.c0 == mk; }
static T add(const T &a, const T &b) { T x = {a.c0 + b.c0, a.c1 + b.c1}; return x; }
static T addi(const T &a, ll i) { T x = {a.c0 + i, a.c1}; return x; }
static bool eqi(const T &a, ll v) { if (a.c1 == 0) return a.c0 == v; if (a.c1 < 0) throw Split(); if (v < a.c0 + a.c1) return false; throw Split(); }
static bool lti(const T &a, ll v) { if (a.c1 == 0) return a.c0 < v; if (a.c1 < 0) throw Split(); if (a.c0 + a.c1 >= v) return false; throw Split(); }
static T half(const T &a) { if (a.c1 & 1) throw Split(); I r = ((a.c0 % 2) + 2) % 2; T x = {(a.c0 - r) / 2, a.c1 / 2}; return x; }
struct S { int kind; V L, R; T K, m; };               // EV2 keeps its list in L
static S mk(int kind) { S s; s.kind = kind; s.K = s.m = num(0); return s; }
static S ev2(const V &t) { S s = mk(EV2); s.L = t; return s; }
static S pw(int kind, const V &L, T K, T m, const V &R) { S s = mk(kind); s.L = L; s.K = K; s.m = m; s.R = R; return s; }
static void addfirst(V &R, const T &n) { if (eqi(n, 0)) return; if (!R.empty() && isblk(R[0])) R[0] = add(R[0], n); else R.insert(R.begin(), n); }
static V cat(const V &a, const V &b) { V r(a); r.insert(r.end(), b.begin(), b.end()); return r; }
static V sub(const V &a, size_t i, size_t j) { return V(a.begin() + i, a.begin() + j); }
static S leftturn(V L, T blk, V rest) {
    if (L.empty()) { addfirst(rest, addi(blk, -1)); if (rest.empty() || !isblk(rest[0])) rest.insert(rest.begin(), num(0)); rest[0] = addi(rest[0], 2); return ev2(rest); }
    T m = L.back(); L.pop_back(); T Q = num(0);
    if (!L.empty() && isblk(L.back())) { Q = L.back(); L.pop_back(); }
    if (is(m, BAR)) return pw(P, L, Q, addi(blk, -1), rest);
    if (is(m, Y)) return pw(W, L, Q, addi(blk, -1), rest);
    return mk(UNKNOWN);
}
static S sweep(const V &L, const V &t) {
    for (size_t i = 0; i < t.size(); i++) if (isblk(t[i]) && eqi(t[i], 0)) return mk(UNKNOWN);
    for (size_t i = 0; i < t.size(); i++) {
        if (is(t[i], BAR) && i >= 1 && is(t[i-1], BAR)) return mk(HALT);
        if (is(t[i], Y)) {
            if (!(i >= 1 && isblk(t[i-1]))) return mk(UNKNOWN);
            V rest(1, num(BAR)); rest.insert(rest.end(), t.begin() + i + 1, t.end());
            return leftturn(cat(L, sub(t, 0, i - 1)), t[i-1], rest);
        }
        if (is(t[i], X)) {
            if (!(i >= 1 && isblk(t[i-1]))) return mk(UNKNOWN);
            V rest = sub(t, i + 1, t.size()); addfirst(rest, num(1));
            S s = leftturn(cat(L, sub(t, 0, i - 1)), t[i-1], rest);
            return s.kind == P || s.kind == W ? s : mk(UNKNOWN);
        }
    }
    V full = cat(L, t); size_t n = full.size();
    if (is(full[n-1], BAR) && n >= 2 && isblk(full[n-2])) return pw(W, sub(full, 0, n - 2), addi(full[n-2], -1), num(0), V());
    if (!isblk(full[n-1])) return mk(UNKNOWN);
    return leftturn(sub(full, 0, n - 1), full[n-1], V());
}
static S after_merge(const V &L0, T B, const V &rest) {
    V L; for (size_t i = 0; i < L0.size(); i++) if (!(isblk(L0[i]) && eqi(L0[i], 0))) L.push_back(L0[i]);
    size_t n = L.size(); V b(1, B);
    if (n == 0) return ev2(cat(b, rest));
    if (n == 1 && is(L[0], BAR)) { b[0] = addi(B, 1); return ev2(cat(b, rest)); }
    if (n == 2 && is(L[0], BAR) && is(L[1], BAR)) { if (!rest.empty()) return mk(UNKNOWN); return leftturn(V(), addi(B, 1), V()); }
    if (is(L[n-1], BAR)) {
        if (n >= 2 && isblk(L[n-2])) return leftturn(sub(L, 0, n - 2), L[n-2], cat(b, rest));
        if (n >= 3 && is(L[n-2], BAR) && isblk(L[n-3]) && !lti(L[n-3], 1)) { V l = sub(L, 0, n - 3); l.push_back(addi(L[n-3], -1)); l.push_back(num(Y)); b[0] = addi(B, 1); return sweep(l, cat(b, rest)); }
        return mk(UNKNOWN);
    }
    if (is(L[n-1], Y)) { V l = sub(L, 0, n - 1); l.push_back(num(BAR)); l.push_back(num(BAR)); b[0] = addi(B, 1); return sweep(l, cat(b, rest)); }
    return mk(UNKNOWN);
}
static S step(S &s) {
    if (s.kind == EV2) {
        if (!isblk(s.L[0])) return mk(UNKNOWN);
        V t(s.L); t[0] = addi(t[0], 1); return sweep(V(1, num(BAR)), t);
    }
    if (s.kind == P) {
        V &L = s.L; T K = s.K, m = s.m; size_t n = L.size();
        if (lti(m, 0)) return mk(UNKNOWN);
        if (eqi(K, 0) && n && is(L[n-1], BAR)) {
            if (n >= 2 && isblk(L[n-2]) && !lti(m, 1)) { V r; r.push_back(num(Y)); r.push_back(addi(m, -1)); r.push_back(num(X)); return after_merge(sub(L, 0, n - 2), L[n-2], cat(r, s.R)); }
            size_t nz = 0; for (size_t i = 0; i < n; i++) nz += !(isblk(L[i]) && eqi(L[i], 0));
            if (nz == 1 && !lti(m, 1)) return mk(HALT);
            return mk(UNKNOWN);
        }
        T h = half(m);
        if (!eqi(h, 0)) { K = add(K, h); m.c0 -= 2 * h.c0; m.c1 -= 2 * h.c1; addfirst(s.R, h); }
        if (eqi(m, 1)) { addfirst(s.R, num(2)); L.push_back(K); L.push_back(num(Y)); return sweep(L, s.R); }
        V rest(1, num(BAR)); rest.insert(rest.end(), s.R.begin(), s.R.end());
        return leftturn(L, addi(K, 1), rest);
    }
    if (s.kind == W) {
        if (lti(s.m, 0)) return mk(UNKNOWN);
        addfirst(s.R, s.m); T r1 = num(0); V rest = s.R;
        if (!rest.empty() && isblk(rest[0])) { r1 = rest[0]; rest.erase(rest.begin()); }
        return after_merge(s.L, addi(add(s.K, r1), 3), rest);
    }
    return s;
}
// Run on from the state s of the class n = r + c1 t (c1 = 0: the number r).  Returns j >= 1 with f(n) = n + 3j,
// -1 split (the state before the rule that needs the split is left in *stuck), -2 halt, -3 no rule, -4 step limit,
// -5 not of the form n + 3j.
static ll run(S s, I r, I c1, S *stuck) {
    S before;
    try {
        for (int i = 0; i < 1000000; i++) {
            before = s; s = step(s);
            if (s.kind == HALT) return -2;
            if (s.kind == UNKNOWN) return -3;
            if (s.kind == EV2 && s.L.size() == 1) {
                I dl = s.L[0].c0 + 1 - r;
                if (s.L[0].c1 != c1 || dl <= 0 || dl % 3) return -5;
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
#include <cmath>
// NEAR=1: for every number run directly, how far its call goes toward a halt: log2(n / smallest A), A = first
// block + 2 at the states  a x | ...  at the blank end.  The largest value per depth is printed at the end
// (not checkpointed: for runs in one piece).
static bool nearmode; static double besth[64]; static I bestn[64];
static double nearh(I n) {
    T n0 = {n - 1, 0}; S s = ev2(V(1, n0)); I amin = n;
    for (int i = 0; i < 1000000; i++) {
        s = step(s); if (s.kind == HALT || s.kind == UNKNOWN || (s.kind == EV2 && s.L.size() == 1)) break;
        if (s.kind == P && s.L.empty() && s.K.c0 == 0 && !s.R.empty() && is(s.R[0], BAR) && s.m.c0 + 1 < amin) amin = s.m.c0 + 1;
    }
    return log2((double)n / (double)amin);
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
    if (nearmode) { double h = nearh(n); if (h > besth[d]) { besth[d] = h; bestn[d] = n; } }
    if (d + 1 >= K) return;
    if (d + 1 == stop) { Unit u; u.s = subst(stuck, 0); u.r = r; out->push_back(u); u.s = subst(stuck, 1); u.r = n; out->push_back(u); return; }
    dfs(subst(stuck, 0), r, d + 1, stop, out); dfs(subst(stuck, 1), n, d + 1, stop, out);
}
static void roots(int stop, std::vector<Unit> *out) {
    for (int r = 0; r < 2; r++) { T n0 = {r - 1, 2}; dfs(ev2(V(1, n0)), r, 1, stop, out); }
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
    if (argc < 3) { fprintf(stderr, "usage: c2classes K D0 PART NPARTS | c2classes K list\n"); return 2; }
    K = atoi(argv[1]); if (K < 2 || K > 62) { fprintf(stderr, "K from 2 to 62\n"); return 2; }
    nearmode = getenv("NEAR") != 0;
    memset(&t, 0, sizeof t); t.dig = 1469598103934665603ULL;
    if (strcmp(argv[2], "list") == 0) {
        listing = true; roots(0, 0);
        for (int d = 1; d < K; d++) printf("depth %d: %lld decided, %lld split\n", d, t.dec[d], t.und[d]);
        printf("FINAL K=%d classes=%lld direct=%lld stops=%lld maxj=%lld at %s dig=%016llx\n", K, t.classes, t.direct, t.bad, t.maxj, t.maxat, t.dig); return 0;
    }
    if (argc < 5) { fprintf(stderr, "usage: c2classes K D0 PART NPARTS\n"); return 2; }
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
    if (nearmode) for (int d = 1; d < K; d++) { char b[48]; str(bestn[d], b); printf("closest with %d bits: n=%s halvings=%.2f\n", d + 1, b, besth[d]); }
    printf("FINAL K=%d part %d/%d classes=%lld direct=%lld stops=%lld maxj=%lld at %s dig=%016llx %s\n", K, part, nparts, t.classes, t.direct, t.bad, t.maxj, t.maxat, t.dig, t.badinfo);
    for (int d = 1; d < K; d++) printf("depth %d: %lld decided, %lld split\n", d, t.dec[d], t.und[d]);
    return 0;
}
