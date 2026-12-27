// Which groups of walls standing close together can lead to a halt?   1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD
//
// A group is a finite word between two long runs of w = 0101111 (a middle group), or the left end of the tape up to
// the first long run (a left group).  Runs of at least G blocks separate groups.  Nothing is taken from the wall
// tables: every step is a cell by cell run of the machine, record to record, with long runs of 30 blocks.
//   left groups    start: one of the six left ends and up to L-1 walls, all gaps < G.  Closed under sweeps; a sweep
//                  that starts a birth is followed until the new wall has 12 blocks on its right.
//   middle groups  start: up to L walls, all gaps < G, and what the left groups send off.  Closed under a sweep.  If
//                  the head gets through, the sweep is also run with a birth at the left end: it must do the same to the group.
// Prints the sizes of the closed sets and every group that halts.  Then N random tapes with a left group and two
// middle groups test that far groups act one by one, with runs of 24 to 60 blocks (last run from 3 when no birth
// starts).  That longer runs behave alike is proved in lean/Groups.lean for groups of two walls and sweeps without a
// birth; for the rest it is tested, not proved.
//
// g++ -O2 -o cc crowdclosure.cpp && ./cc 2 12 40000      about 20 s
//                                   ./cc 3 12 40000      a few minutes
//                                   ./cc 4 SUM [PART OF MAX]   which groups of 4 walls, gaps adding up to SUM, can halt;
//                                                        PART of OF only, at most MAX groups printed (default 2)
//                                   ./cc 5 SUM           the same for a left end and 3 walls
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using std::map; using std::set; using std::vector; typedef std::string S;

// table: write, move, next (states A..F = 0..5); E reading 0 halts
static const int WR[6][2] = {{1, 0}, {0, 0}, {1, 1}, {1, 1}, {0, 1}, {0, 0}};
static const int MV[6][2] = {{1, -1}, {1, -1}, {-1, -1}, {1, -1}, {0, 1}, {-1, 1}};
static const int NX[6][2] = {{1, 5}, {2, 2}, {0, 3}, {4, 2}, {-1, 0}, {2, 3}};
static const S w = "0101111", TAIL = "010111";
static const S WALL[10] = {"01011", "01111", "0101101", "11", "01", "1111", "0101", "011111", "1", "011"};
static const S LEFT[6] = {"1101", "111111", "111101111", "1111", "11", "101111"};
static int G = 12;
static int NEWGAP = 3;  // a birth is followed until this many blocks stand right of the new wall
static const int LR = 30;

static S rep(int n) { S r; while (n-- > 0) r += w; return r; }

// From tape t (head in B on the blank after it) to the next settled record: after one sweep, or, when that sweep
// leaves the usual form of the right end, after the birth.  lr: blocks of the last long run.  Without the tail.
static bool sweep(const S &t0, int lr, S &out, int &passes) {
    S t = t0 + TAIL; static vector<char> a; a.assign(t.size() + 4400, 0);
    int o = 400; for (size_t i = 0; i < t.size(); i++) a[o + i] = t[i] - '0';
    int h = o + t.size(), hi = h - 1, q = 1; passes = 0;
    for (long st = 0; st < 5000000; st++) {
        int b = a[h];
        if (q == 4 && !b) { out = "HALT"; return false; }
        a[h] = WR[q][b]; int m = MV[q][b]; q = NX[q][b];
        if (h > hi) hi = h;
        h += m;
        if (h < 2 || h + 2 >= (int)a.size()) { out = "LONG"; return false; }
        if (q == 1 && h > hi) {
            passes++; int l = 0; while (l < h && !a[l]) l++;
            S r; for (int i = l; i < h; i++) r += char('0' + a[i]);
            if (r.size() < 6 || r.substr(r.size() - 6) != TAIL) continue;
            r.resize(r.size() - 6); int k = 0;
            while ((int)r.size() >= 7 * (k + 1) && r.compare(r.size() - 7 * (k + 1), 7, w) == 0) k++;
            if ((passes == 1 && k >= lr) || (passes > 1 && k >= NEWGAP)) { r.resize(r.size() - 7 * k); out = r; return true; }
        }
    }
    out = "LOOP"; return false;
}

// cut at runs of at least g blocks; the first piece is the left group (possibly empty)
static vector<S> cut(const S &t, int g) {
    vector<S> v; S x = t;
    for (;;) {
        size_t p = x.find(rep(g)); if (p == S::npos) break;
        v.push_back(x.substr(0, p)); while (x.compare(p, 7, w) == 0) p += 7; x = x.substr(p);
    }
    v.push_back(x); return v;
}

// a word beside a long run: whole blocks at that side belong to the run
static S canon(S x, bool left) {
    while (x.size() >= 7 && x.compare(x.size() - 7, 7, w) == 0) x.resize(x.size() - 7);
    while (!left && x.compare(0, 7, w) == 0) x = x.substr(7);
    return x;
}

struct Closure { bool left; set<S> seen; vector<S> todo; map<S, S> bad;
    void add(const S &y) { S x = canon(y, left); if (seen.insert(x).second) todo.push_back(x); } };

static const S BIRTH = "111111";             // the left end that starts a birth
static const S PLAIN = "111101111";           // a left end that only turns the head back

// the image of a far middle group x under one sweep with left group l (its new wall left out); ok = false: halt
static S image(const S &l, const S &x, int a, int b, bool &ok, int &p) {
    S r; ok = sweep(l + rep(a) + x + rep(b), b, r, p); if (!ok) return r;
    vector<S> v = cut(r, 18); S o; size_t n = v.size() - (p > 1 ? 1 : 0);
    for (size_t i = 1; i < n; i++) o += (i > 1 ? "|" : "") + v[i];
    return o;
}

static long through_ = 0;  // middle groups that let the head through
static vector<S> special;
static void closeMiddle(Closure &M) {
    while (M.todo.size()) {
        S x = M.todo.back(); M.todo.pop_back(); if (x.empty()) continue;
        S r; int p; bool ok = sweep(PLAIN + rep(LR) + x + rep(LR), LR, r, p);
        if (!ok) { M.bad[x] = "sweep " + r; continue; }
        if (p > 1) special.push_back(x);      // it turns the head back and starts a birth itself
        vector<S> v = cut(r, G); for (size_t j = 1; j < v.size(); j++) M.add(v[j]);
        if (cut(r, 18)[0] == PLAIN) continue;
        through_++;
        S y = image(PLAIN, x, LR, LR, ok, p); if (p > 1) M.bad[x] += "birth and through";
        S z = image(BIRTH, x, LR, LR, ok, p);
        if (!ok) M.bad[x] += "birth " + z;
        else if (p == 1) M.bad[x] += "birth stopped";
        else if (y != z) M.bad[x] += "birth gives " + z + ", a sweep " + y;
    }
}

// Can group x come to a halt, with a birth allowed whenever the head gets through and nothing else near?
static std::unordered_map<S, char> known;
static bool canHalt(S x) {
    vector<S> path; bool res = false;
    while (true) {
        x = canon(x, false); auto it = known.find(x);
        if (it != known.end()) { res = it->second; break; }
        known[x] = 0; path.push_back(x); if (x.empty()) break;
        S r; int p;
        if (!sweep(PLAIN + rep(LR) + x + rep(LR), LR, r, p)) { res = true; break; }
        vector<S> v = cut(r, G);
        if (v[0] != PLAIN) { S q; if (!sweep(BIRTH + rep(LR) + x + rep(LR), LR, q, p)) { res = true; break; } }
        if (v.size() != 2) break;             // it has fallen apart into smaller groups
        x = v[1];
    }
    if (res) for (auto &y : path) known[y] = 1;
    return res;
}

// The same for a left group.
static bool canHaltLeft(S x) {
    vector<S> path; bool res = false;
    while (true) {
        x = canon(x, true); auto it = known.find(x);
        if (it != known.end()) { res = it->second; break; }
        known[x] = 0; path.push_back(x);
        S r; int p; if (!sweep(x + rep(LR), LR, r, p)) { res = true; break; }
        x = cut(r, G)[0];
    }
    if (res) for (auto &y : path) known[y] = 1;
    return res;
}

static int SHOW = 2;
static void four(int sum, int part, int of, bool left) {
    long n = 0, bad = 0; int id = 0, big = 0;
    for (int g1 = 0; g1 <= sum; g1++) for (int g2 = 0; g1 + g2 <= sum; g2++) { int g3 = sum - g1 - g2;
        if (id++ % of != part || std::max(g1, std::max(g2, g3)) >= G) continue;
        for (int c = 0; c < (left ? 6000 : 10000); c++) { n++;
            S rest = rep(g1) + WALL[c / 100 % 10] + rep(g2) + WALL[c / 10 % 10] + rep(g3) + WALL[c % 10];
            if (left ? !canHaltLeft(LEFT[c / 1000] + rest) : !canHalt(WALL[c / 1000] + rest)) continue;
            big = std::max(big, std::max(g1, std::max(g2, g3)));
            if (bad++ < SHOW) printf("  digits %04d gaps %d %d %d\n", c, g1, g2, g3); }
    }
    printf("gaps adding up to %d, part %d: %ld groups, %ld can halt, largest gap in one %d\n", sum, part, n, bad, big);
}

int main(int c, char **v) {
    int L = atoi(v[1]); setvbuf(stdout, 0, _IOLBF, 0);
    if (L >= 4) { if (c > 5) SHOW = atoi(v[5]); four(atoi(v[2]), c > 3 ? atoi(v[3]) : 0, c > 4 ? atoi(v[4]) : 1, L == 5); return 0; }
    G = atoi(v[2]); int N = c > 3 ? atoi(v[3]) : 0;
    Closure A{true}, M{false};
    vector<S> cur(LEFT, LEFT + 6);
    for (int l = 0; l < L; l++) { for (auto &x : cur) A.add(x); if (l == L - 1) break;
        vector<S> n; for (auto &x : cur) for (auto &y : WALL) for (int g = 0; g < G; g++) n.push_back(x + rep(g) + y); cur = n; }
    size_t a0 = A.seen.size(); vector<S> births; NEWGAP = 12;
    while (A.todo.size()) {
        S x = A.todo.back(); A.todo.pop_back(); S r; int p;
        if (!sweep(x + rep(LR), LR, r, p)) { A.bad[x] = r; continue; }
        if (p > 1) births.push_back(x);
        vector<S> u = cut(r, G); A.add(u[0]); for (size_t j = 1; j < u.size(); j++) M.add(u[j]);
    }
    printf("left groups: %zu at the start, %zu closed, %zu births, %zu bad\n", a0, A.seen.size(), births.size(), A.bad.size());
    for (auto &b : A.bad) printf("  %s %s\n", b.first.c_str(), b.second.c_str());
    NEWGAP = 3;
    cur.assign(WALL, WALL + 10);
    for (int l = 1; l <= L; l++) { for (auto &x : cur) M.add(x); if (l == L) break;
        vector<S> n; for (auto &x : cur) for (auto &y : WALL) for (int g = 0; g < G; g++) n.push_back(x + rep(g) + y); cur = n; }
    size_t m0 = M.seen.size(); closeMiddle(M);
    printf("middle groups: %zu at the start, %zu closed, %ld let the head through, %zu bad\n", m0, M.seen.size(), through_, M.bad.size());
    if (special.size()) { printf("  turn the head back and start a birth themselves:"); for (auto &x : special) printf(" %s", x.c_str()); puts(""); }
    int k = 0; for (auto &b : M.bad) if (k++ < 20) printf("  %s %s\n", b.first.c_str(), b.second.c_str());
    // far groups do not influence each other
    vector<S> AL, ML, MT; for (auto &x : A.seen) if (std::find(births.begin(), births.end(), x) == births.end()) AL.push_back(x); std::mt19937 R(1);
    for (auto &x : M.seen) if (x != "") ML.push_back(x);
    auto spec = [&](const S &z) { return std::find(special.begin(), special.end(), z) != special.end(); };
    auto thru = [&](const S &z) { S r; int p; return sweep(PLAIN + rep(LR) + z + rep(LR), LR, r, p) && cut(r, 18)[0] != PLAIN; };
    for (int i = 0; i < 400000 && MT.size() < 3000; i++) { S x = ML[R() % ML.size()]; bool ok; int p; image(BIRTH, x, LR, LR, ok, p); if (ok && p > 1 && thru(x)) MT.push_back(x); }
    long same = 0, diff = 0, nb = 0;
    for (int i = 0; i < N; i++) {
        bool birth = i % 2; S l = birth ? births[R() % births.size()] : AL[R() % AL.size()];
        S x = birth ? MT[R() % MT.size()] : ML[R() % ML.size()], y = birth ? MT[R() % MT.size()] : ML[R() % ML.size()];
        int g1 = 24 + R() % 37, g2 = 24 + R() % 37, g3 = (birth || spec(x) || spec(y) ? 32 : 3) + R() % 29, p, q; bool ok, o1, o2, o3; S r;
        ok = sweep(l + rep(g1) + x + rep(g2) + y + rep(g3), g3, r, p);
        // expected: the right group first; the head goes on only through groups that let it through
        S lone; int pl; o3 = sweep(l + rep(LR), LR, lone, pl);
        bool ty = thru(y), tx = ty && thru(x);
        S ey = image(PLAIN, y, 34, 34, o2, q), ex = ty ? image(PLAIN, x, 34, 34, o1, q) : x, born;
        if (tx) { if (pl > 1) born = cut(lone, 18).back(); }
        else if (spec(ty ? x : y)) { S t; sweep(PLAIN + rep(LR) + (ty ? x : y) + rep(LR), LR, t, q); born = cut(t, 18).back(); }
        bool b = born != "";
        if (!ok || !o3) { diff++; continue; }
        vector<S> u = cut(r, 18), e = cut(tx ? lone : l, 18); vector<S> want; want.push_back(e[0]);
        size_t en = e.size() - (tx && b ? 1 : 0); for (size_t j = 1; j < en; j++) want.push_back(e[j]);
        want.push_back(ex); want.push_back(ey); if (b) want.push_back(born);
        S s1, s2; for (auto &z : want) if (z != "") s1 += z + "|"; for (auto &z : u) if (z != "") s2 += z + "|";
        nb += b; if (s1 == s2) same++; else if (diff++ < 5) printf("  DIFF %s + %s + %s\n     want %s\n     got  %s\n", l.c_str(), x.c_str(), y.c_str(), s1.c_str(), s2.c_str());
    }
    if (N) printf("random tapes with three far groups: %ld as computed one by one (%ld births), %ld not\n", same, nb, diff);
}
