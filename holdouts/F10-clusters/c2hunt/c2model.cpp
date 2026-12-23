// The one-number map f of 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA--- computed with the arithmetic list model
// (model.py, same rules, same names).  Same commands, checkpoint files and digest as c2hunt.cpp, so a run of this
// program can be compared with a run of the exact accelerator: equal `calls` and `dig` mean equal f values.
//   c2model orbit N_END | scan N0 N1 | table N0 N1
// The model is checked, not proved (README); a stop "NO-RULE" means a situation the model has no rule for.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <unistd.h>
typedef long long ll; typedef std::vector<ll> V;
enum { BAR = -1, Y = -2, X = -3 };
enum { EV2, P, W, HALT, UNKNOWN };
struct S { int kind; V L, R; ll K, m; };            // EV2 keeps its list in L
static S mk(int kind) { S s; s.kind = kind; s.K = s.m = 0; return s; }
static S ev2(const V &t) { S s = mk(EV2); s.L = t; return s; }
static S pw(int kind, const V &L, ll K, ll m, const V &R) { S s = mk(kind); s.L = L; s.K = K; s.m = m; s.R = R; return s; }
static void addfirst(V &R, ll n) { if (!n) return; if (!R.empty() && R[0] >= 0) R[0] += n; else R.insert(R.begin(), n); }
static V cat(const V &a, const V &b) { V r(a); r.insert(r.end(), b.begin(), b.end()); return r; }
static V sub(const V &a, size_t i, size_t j) { return V(a.begin() + i, a.begin() + j); }
static S leftturn(V L, ll blk, V rest) {
    if (L.empty()) { addfirst(rest, blk - 1); if (rest.empty() || rest[0] < 0) rest.insert(rest.begin(), 0); rest[0] += 2; return ev2(rest); }
    ll m = L.back(); L.pop_back(); ll Q = 0;
    if (!L.empty() && L.back() >= 0) { Q = L.back(); L.pop_back(); }
    if (m == BAR) return pw(P, L, Q, blk - 1, rest);
    if (m == Y) return pw(W, L, Q, blk - 1, rest);
    return mk(UNKNOWN);
}
static S sweep(const V &L, const V &t) {
    for (size_t i = 0; i < t.size(); i++) if (t[i] == 0) return mk(UNKNOWN);
    for (size_t i = 0; i < t.size(); i++) {
        if (t[i] == BAR && i >= 1 && t[i-1] == BAR) return mk(HALT);
        if (t[i] == Y) {
            if (!(i >= 1 && t[i-1] >= 0)) return mk(UNKNOWN);
            V rest(1, BAR); rest.insert(rest.end(), t.begin() + i + 1, t.end());
            return leftturn(cat(L, sub(t, 0, i - 1)), t[i-1], rest);
        }
        if (t[i] == X) {
            if (!(i >= 1 && t[i-1] >= 0)) return mk(UNKNOWN);
            V rest = sub(t, i + 1, t.size()); addfirst(rest, 1);
            S s = leftturn(cat(L, sub(t, 0, i - 1)), t[i-1], rest);
            return s.kind == P || s.kind == W ? s : mk(UNKNOWN);
        }
    }
    V full = cat(L, t); size_t n = full.size();
    if (full[n-1] == BAR && n >= 2 && full[n-2] >= 0) return pw(W, sub(full, 0, n - 2), full[n-2] - 1, 0, V());
    if (full[n-1] < 0) return mk(UNKNOWN);
    return leftturn(sub(full, 0, n - 1), full[n-1], V());
}
static S after_merge(const V &L0, ll B, const V &rest) {
    V L; for (size_t i = 0; i < L0.size(); i++) if (L0[i] != 0) L.push_back(L0[i]);
    size_t n = L.size(); V b(1, B);
    if (n == 0) return ev2(cat(b, rest));
    if (n == 1 && L[0] == BAR) { b[0] = B + 1; return ev2(cat(b, rest)); }
    if (n == 2 && L[0] == BAR && L[1] == BAR) { if (!rest.empty()) return mk(UNKNOWN); return leftturn(V(), B + 1, V()); }
    if (L[n-1] == BAR) {
        if (n >= 2 && L[n-2] >= 0) return leftturn(sub(L, 0, n - 2), L[n-2], cat(b, rest));
        if (n >= 3 && L[n-2] == BAR && L[n-3] >= 1) { V l = sub(L, 0, n - 3); l.push_back(L[n-3] - 1); l.push_back(Y); b[0] = B + 1; return sweep(l, cat(b, rest)); }
        return mk(UNKNOWN);
    }
    if (L[n-1] == Y) { V l = sub(L, 0, n - 1); l.push_back(BAR); l.push_back(BAR); b[0] = B + 1; return sweep(l, cat(b, rest)); }
    return mk(UNKNOWN);
}
static S step(S &s) {
    if (s.kind == EV2) {
        if (s.L[0] < 0) return mk(UNKNOWN);
        V t(s.L); t[0] += 1; return sweep(V(1, BAR), t);
    }
    if (s.kind == P) {
        V &L = s.L; ll K = s.K, m = s.m; size_t n = L.size();
        if (m < 0) return mk(UNKNOWN);
        if (K == 0 && n && L[n-1] == BAR) {
            if (n >= 2 && L[n-2] >= 0 && m >= 1) { V r; r.push_back(Y); r.push_back(m - 1); r.push_back(X); return after_merge(sub(L, 0, n - 2), L[n-2], cat(r, s.R)); }
            size_t nz = 0; for (size_t i = 0; i < n; i++) nz += L[i] != 0;
            if (nz == 1 && m >= 1) return mk(HALT);
            return mk(UNKNOWN);
        }
        ll h = m / 2; if (h) { K += h; m -= 2 * h; addfirst(s.R, h); }
        if (m == 1) { addfirst(s.R, 2); L.push_back(K); L.push_back(Y); return sweep(L, s.R); }
        V rest(1, BAR); rest.insert(rest.end(), s.R.begin(), s.R.end());
        return leftturn(L, K + 1, rest);
    }
    if (s.kind == W) {
        if (s.m < 0) return mk(UNKNOWN);
        addfirst(s.R, s.m); ll r1 = 0; V rest = s.R;
        if (!rest.empty() && rest[0] >= 0) { r1 = rest[0]; rest.erase(rest.begin()); }
        return after_merge(s.L, s.K + r1 + 3, rest);
    }
    return s;
}
// f(n), or -2 halt, -3 no rule, -4 step limit
static ll F(ll n) {
    S s = ev2(V(1, n - 1));
    for (int i = 0; i < 100000000; i++) {
        s = step(s);
        if (s.kind == HALT) return -2;
        if (s.kind == UNKNOWN) return -3;
        if (s.kind == EV2 && s.L.size() == 1) return s.L[0] + 1;
    }
    return -4;
}
struct St { char mode[8]; long long n, end, calls, bad; long long hist[64]; long long maxj, argmax; unsigned long long dig; char badinfo[200]; };
static const char *dir;
static void save(const St &t, bool done) {
    char tmp[4096], fin[4096]; snprintf(tmp, sizeof tmp, "%s/state.txt.tmp", dir); snprintf(fin, sizeof fin, "%s/state.txt", dir);
    FILE *f = fopen(tmp, "w"); if (!f) { perror("checkpoint"); exit(1); }
    fprintf(f, "%s %lld %lld %lld %lld %lld %lld %016llx\n", t.mode, t.n, t.end, t.calls, t.bad, t.maxj, t.argmax, t.dig);
    for (int j = 0; j < 64; j++) fprintf(f, "%lld%c", t.hist[j], j == 63 ? '\n' : ' ');
    fprintf(f, "%s\n", t.badinfo[0] ? t.badinfo : "-");
    fflush(f); fsync(fileno(f)); fclose(f); if (rename(tmp, fin)) { perror("rename"); exit(1); }
    snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", dir); snprintf(fin, sizeof fin, "%s/PROGRESS", dir);
    f = fopen(tmp, "w");
    if (f) { fprintf(f, "%s n=%lld end=%lld calls=%lld stops=%lld maxj=%lld at %lld dig=%016llx%s%s%s\n", t.mode, t.n, t.end, t.calls, t.bad, t.maxj, t.argmax, t.dig,
                     t.badinfo[0] ? " FIRST STOP: " : "", t.badinfo, done ? " DONE" : ""); fclose(f); rename(tmp, fin); }
}
static bool load(St &t) {
    char fin[4096]; snprintf(fin, sizeof fin, "%s/state.txt", dir); FILE *f = fopen(fin, "r"); if (!f) return false;
    bool ok = fscanf(f, "%7s %lld %lld %lld %lld %lld %lld %llx", t.mode, &t.n, &t.end, &t.calls, &t.bad, &t.maxj, &t.argmax, &t.dig) == 8;
    for (int j = 0; ok && j < 64; j++) ok = fscanf(f, "%lld", &t.hist[j]) == 1;
    if (ok) { ok = fscanf(f, " %199[^\n]", t.badinfo) == 1; if (ok && strcmp(t.badinfo, "-") == 0) t.badinfo[0] = 0; }
    fclose(f); if (!ok) { fprintf(stderr, "bad checkpoint\n"); exit(1); } return true;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: c2model orbit N_END | scan N0 N1 | table N0 N1\n"); return 2; }
    if (strcmp(argv[1], "table") == 0) {
        for (long long n = atoll(argv[2]); n <= atoll(argv[3]); n++) { long long r = F(n); if (r == -2) printf("%lld HALT 0\n", n); else if (r < 0) printf("%lld NORULE 0\n", n); else printf("%lld %lld 0\n", n, r); }
        return 0;
    }
    dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
    bool orbit = strcmp(argv[1], "orbit") == 0;
    St t; memset(&t, 0, sizeof t); t.dig = 1469598103934665603ULL;
    if (!load(t)) { strcpy(t.mode, orbit ? "orbit" : "scan"); t.n = orbit ? 2 : atoll(argv[2]); t.end = orbit ? atoll(argv[2]) : atoll(argv[3]); }
    else if (strcmp(t.mode, orbit ? "orbit" : "scan")) { fprintf(stderr, "checkpoint is for another mode\n"); return 1; }
    time_t last = time(0); int tick = 0;
    while (t.n < t.end && !(orbit && t.bad)) {
        long long r = F(t.n); t.calls++;
        if (r < 0) {
            t.bad++;
            if (!t.badinfo[0]) snprintf(t.badinfo, sizeof t.badinfo, "n=%lld %s steps=%s", t.n, r == -2 ? "HALT" : r == -3 ? "NO-RULE" : "STEP-LIMIT", "model");
            printf("STOP n=%lld code=%lld\n", t.n, r); fflush(stdout);
            if (orbit) break;
        } else {
            long long dl = r - t.n;
            if (dl <= 0 || dl % 3) { t.bad++; if (!t.badinfo[0]) snprintf(t.badinfo, sizeof t.badinfo, "n=%lld f=%lld NOT-N+3J", t.n, r); if (orbit) break; }
            else { long long j = dl / 3; t.hist[j < 63 ? j : 63]++; if (j > t.maxj) { t.maxj = j; t.argmax = t.n; } t.dig = (t.dig ^ (unsigned long long)r) * 1099511628211ULL; }
        }
        t.n = orbit ? r : t.n + 1;
        if (++tick >= 20000) { tick = 0; if (time(0) - last >= 120) { save(t, false); last = time(0); } }
    }
    save(t, true);
    printf("FINAL %s n=%lld calls=%lld stops=%lld maxj=%lld dig=%016llx %s\n", t.mode, t.n, t.calls, t.bad, t.maxj, t.dig, t.badinfo);
    return 0;
}
