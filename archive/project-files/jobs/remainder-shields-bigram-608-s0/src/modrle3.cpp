// modrle: closed abstract tape languages with run lengths mod M and global weights mod W.
//
// Abstract configuration: state q, head symbol h, and for each side (read outward from the head)
//   a list of at most K run tokens (symbol, length class), then a TAIL: any sequence of tokens from a
//   set S, followed by blank, whose weights add up to (sumOnes mod W, numOneRuns mod W).
// Length class: exact length 1..T-1, or "big": length >= T and length == r (mod M).
// Every step of the abstract system over-approximates the machine's steps (nondeterministic splits when a
// big run shrinks or a token is pulled out of the tail).  The set reachable from the blank tape is therefore
// closed; if no reachable abstract configuration can fire a halting transition, the machine never halts.
//
// usage: modrle MACHINE T M K W [MAXSTATES]     (W = 0: no weights)
// output one line: SAFE states=N | HALT states=N depth=D | LIMIT states=N
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <deque>
#include <unordered_map>
using namespace std;

static int T, M, K, W;
static int NCLS;              // classes per symbol: (T-1) exact + M big
static int tw[3][16];          // transitions: write, dir(+1 R / -1 L), next (-1 halt)  [state*2+sym]
static int nst;

struct Side {
    uint8_t n;                // tokens in list
    uint8_t tok[8];           // token id: sym*NCLS + cls
    uint8_t E;                // tail may be empty (blank)
    uint8_t ws, wc;           // tail weights: sum of 1-lengths mod W, count of 1-runs mod W
    uint64_t F;               // possible first tokens of the tail
    uint64_t B;               // possible last tokens of the tail
    uint64_t P[64];           // allowed adjacent pairs (t -> next token farther out)
};
struct Cfg { uint8_t q, h; Side L, R; };

static inline int tsym(int t) { return t / NCLS; }
static inline int tcls(int t) { return t % NCLS; }
// class -> (exact?) ; exact length = cls+1 for cls < T-1 ; big residue = cls-(T-1)
static inline int wlen(int t) {   // length mod W (W divides M required when big)
    int c = tcls(t);
    if (c < T - 1) return (c + 1) % W;
    return (c - (T - 1)) % W;
}
static inline void addw(Side &s, int t, int sign) {
    if (!W || tsym(t) != 1) return;
    s.ws = (uint8_t)(((int)s.ws + sign * wlen(t) + 4 * W) % W);
    s.wc = (uint8_t)(((int)s.wc + sign + 4 * W) % W);
}
static inline int mk(int sym, int len_exact_or_neg, int res) {  // helper
    if (len_exact_or_neg > 0) return sym * NCLS + (len_exact_or_neg - 1);
    return sym * NCLS + (T - 1) + res;
}
// token after adding one cell
static inline int grow(int t) {
    int s = tsym(t), c = tcls(t);
    if (c < T - 1) {
        int len = c + 2;
        if (len <= T - 1) return mk(s, len, 0);
        return mk(s, -1, len % M);
    }
    int r = c - (T - 1);
    return mk(s, -1, (r + 1) % M);
}
// possible tokens after removing one cell: returns count, out[] (-1 = vanished)
static inline int shrink(int t, int out[2]) {
    int s = tsym(t), c = tcls(t);
    if (c < T - 1) {
        int len = c + 1;
        out[0] = len - 1 == 0 ? -1 : mk(s, len - 1, 0);
        return 1;
    }
    int r = c - (T - 1), n = 0;
    // length L >= T, L == r mod M. L-1 == T-1 possible iff T == r mod M.
    if (T % M == r) out[n++] = (T - 1 == 0) ? -1 : mk(s, T - 1, 0);
    out[n++] = mk(s, -1, ((r - 1) % M + M) % M);  // L >= T+1 always possible
    return n;
}
static inline bool tailEmptyOk(const Side &s) { return !W || (s.ws == 0 && s.wc == 0); }

static int NT;
static string key(const Cfg &c) {
    string k;
    k.push_back((char)c.q); k.push_back((char)c.h);
    for (const Side *s : {&c.L, &c.R}) {
        k.push_back((char)s->n);
        for (int i = 0; i < s->n; i++) k.push_back((char)s->tok[i]);
        k.push_back((char)s->E); k.push_back((char)s->ws); k.push_back((char)s->wc);
        k.append((const char *)&s->F, 8);
        k.append((const char *)&s->B, 8);
        k.append((const char *)s->P, 8 * NT);
    }
    return k;
}
static inline bool blankTail(const Side &s) { return s.E && s.F == 0; }

// normalise side: drop far 0-token if tail is exactly blank; overflow to tail
static void tailPush(Side &s, int t) {
    if (blankTail(s)) { if (tsym(t) == 0) return; s.B |= 1ull << t; s.F = 1ull << t; s.E = 0; addw(s, t, +1); return; }
    s.P[t] |= s.F;
    if (s.E) s.B |= 1ull << t;
    s.F = 1ull << t; s.E = 0;
    addw(s, t, +1);
}
static void norm(Side &s) {
    while (s.n > K) { int t = s.tok[s.n - 1]; s.n--; tailPush(s, t); }
    while (s.n > 0 && blankTail(s) && tsym(s.tok[s.n - 1]) == 0) s.n--;
}
static void push(Side &s, int sym) {
    if (s.n > 0 && tsym(s.tok[0]) == sym) { s.tok[0] = (uint8_t)grow(s.tok[0]); }
    else {
        if (sym == 0 && s.n == 0 && blankTail(s)) return;  // absorbed by blank
        memmove(s.tok + 1, s.tok, s.n); s.tok[0] = (uint8_t)mk(sym, T >= 2 ? 1 : -1, 1 % M); s.n++;
    }
    norm(s);
}
static void pop(const Side &s, vector<pair<int, Side>> &out) {
    out.clear();
    if (s.n > 0) {
        int o[2], n = shrink(s.tok[0], o);
        for (int i = 0; i < n; i++) {
            Side t = s;
            if (o[i] < 0) { memmove(t.tok, t.tok + 1, t.n - 1); t.n--; }
            else t.tok[0] = (uint8_t)o[i];
            norm(t);
            out.push_back({tsym(s.tok[0]), t});
        }
        return;
    }
    if (s.E) out.push_back({0, s});   // weights are zero whenever E is set
    for (int t = 0; t < NT; t++) if (s.F >> t & 1) {
        Side u = s; addw(u, t, -1);
        u.F = s.P[t];
        u.E = (s.B >> t & 1) && (!W || (u.ws == 0 && u.wc == 0));
        if (u.F == 0 && !u.E) continue;
        if (u.F == 0 && u.E) { u.B = 0; memset(u.P, 0, sizeof u.P); }
        u.n = 1; u.tok[0] = (uint8_t)t;
        int o[2], n = shrink(t, o);
        for (int i = 0; i < n; i++) {
            Side v = u;
            if (o[i] < 0) v.n = 0; else v.tok[0] = (uint8_t)o[i];
            norm(v);
            out.push_back({tsym(t), v});
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    const char *mach = argv[1];
    T = atoi(argv[2]); M = atoi(argv[3]); K = atoi(argv[4]); W = atoi(argv[5]);
    long maxst = argc > 6 ? atol(argv[6]) : 2000000;
    if (W && M % W) { fprintf(stderr, "W must divide M\n"); return 1; }
    NCLS = (T - 1) + M; NT = 2 * NCLS;
    if (2 * NCLS > 64 || K > 8) { fprintf(stderr, "too many classes\n"); return 1; }
    // parse machine
    int len = strlen(mach); nst = (len + 1) / 7;
    for (int s = 0; s < nst; s++) for (int y = 0; y < 2; y++) {
        const char *p = mach + s * 7 + y * 3;
        if (p[2] == '-' || p[0] == '-') { tw[0][s * 2 + y] = -1; continue; }
        tw[0][s * 2 + y] = p[0] - '0';
        tw[1][s * 2 + y] = p[1] == 'R' ? 1 : -1;
        tw[2][s * 2 + y] = p[2] - 'A';
    }
    unordered_map<string, int> seen;
    deque<pair<Cfg, int>> q;
    Cfg c0; memset(&c0, 0, sizeof c0); c0.L.E = c0.R.E = 1;
    seen[key(c0)] = 0; q.push_back({c0, 0});
    vector<pair<int, Side>> pops;
    while (!q.empty()) {
        Cfg c = q.front().first; int d = q.front().second; q.pop_front();
        int idx = c.q * 2 + c.h;
        if (tw[0][idx] < 0) { printf("HALT states=%zu depth=%d\n", seen.size(), d); return 0; }
        int w = tw[0][idx], dir = tw[1][idx], nq = tw[2][idx];
        Side from = dir > 0 ? c.R : c.L, to = dir > 0 ? c.L : c.R;
        push(to, w);
        pop(from, pops);
        for (auto &pr : pops) {
            Cfg n; n.q = (uint8_t)nq; n.h = (uint8_t)pr.first;
            if (dir > 0) { n.L = to; n.R = pr.second; } else { n.R = to; n.L = pr.second; }
            string k = key(n);
            if (seen.find(k) == seen.end()) {
                seen[k] = d + 1;
                q.push_back({n, d + 1});
                if ((long)seen.size() > maxst) { printf("LIMIT states=%zu\n", seen.size()); return 0; }
            }
        }
    }
    printf("SAFE states=%zu\n", seen.size());
    return 0;
}
