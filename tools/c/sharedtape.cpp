/* Turing machine on a tape of shared trees that remembers every crossing (exact, any machine with at most 8 states).

   The tape is cut into blocks of K cells at fixed places, and blocks are joined in pairs, pairs of pairs and so on.  Equal trees are stored
   once.  When the head enters a tree at one side in some state, the way it leaves (new tree, side, state, number of steps) is worked out from
   the two halves and remembered.  A machine that passes many times over tape that it hardly changes gets faster and faster in this way.
   The Lean counterpart, with proofs, is tools/lean/TM/SharedTape.lean.

   build: g++ -O3 -march=native -o sharedtape sharedtape.cpp
   usage: sharedtape MACHINE SECONDS [K=16] [LG=24]
     K   cells in a block, at most 16
     LG  each of the two hash tables has 2^LG places (LG 24: about 1.5 GB in all)
   Prints the steps made after 1, 2, 4, ... seconds and at the end; or "halts after N steps" (the halting transition counted).
   A block or a node in which the machine loops for ever makes the program hang. */
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef unsigned u32;

static const u32 LEAF = 65536;  // numbers below: blocks; others: places in `node`
struct Pair { u32 a, b; };
struct Hash {
    vector<u64> key;
    vector<u32> val;
    u64 n = 0, mask = 0;
    void init(int lg) { key.assign(1ull << lg, ~0ull); val.assign(1ull << lg, 0); mask = (1ull << lg) - 1; n = 0; }
    void clear() { fill(key.begin(), key.end(), ~0ull); n = 0; }
    bool full() const { return n > (mask + 1) / 8 * 7; }
    u32 &at(u64 k, bool &found) {
        u64 i = (k * 0x9E3779B97F4A7C15ull) >> 30 & mask;
        while (key[i] != ~0ull && key[i] != k) i = (i + 1) & mask;
        found = key[i] == k;
        if (!found) { key[i] = k; n++; }
        return val[i];
    }
};
struct Res { u32 tree; signed char state; bool right; u128 steps; };  // state -1: halt

static int K = 16, epoch = 0, T[8][2][3];
static vector<Pair> node;
static vector<Res> res;
static Hash nodes, memo;

static u32 join(u32 a, u32 b) {
    bool found;
    u32 &x = nodes.at((u64)a << 32 | b, found);
    if (found) return x;
    u32 y = x = LEAF + node.size();
    node.push_back({a, b});
    if (nodes.full()) nodes.clear();  // in the middle of a long crossing: equal nodes may be stored twice from now on
    return y;
}

static Res inBlock(u32 w, int s, bool fromRight) {
    int p = fromRight ? K - 1 : 0;
    u128 n = 0;
    while (p >= 0 && p < K) {
        const int *q = T[s][w >> p & 1];
        if (q[2] < 0) return {w, -1, false, n};
        w = (w & ~(1u << p)) | (u32)q[0] << p;
        p += q[1];
        s = q[2];
        n++;
    }
    return {w, (signed char)s, p >= K, n};
}

static Res cross(u32 t, int s, bool fromRight) {
    bool found;
    u32 &place = memo.at((u64)t << 4 | s << 1 | fromRight, found);
    if (found) return res[place];
    u32 id = place = res.size();
    int ep = epoch;
    res.push_back({0, 0, false, 0});
    Res r;
    if (t < LEAF) r = inBlock(t, s, fromRight);
    else {
        Pair p = node[t - LEAF];
        u128 n = 0;
        bool inB = fromRight;
        for (;;) {
            u32 &h = inB ? p.b : p.a;
            Res q = cross(h, s, fromRight);
            h = q.tree;
            n += q.steps;
            s = q.state;
            if (s < 0) { r = {t, -1, false, n}; break; }
            if (inB == q.right) { r = {join(p.a, p.b), (signed char)s, q.right, n}; break; }
            inB = !inB;
            fromRight = !q.right;
        }
    }
    if (ep == epoch) {
        res[id] = r;
        if (memo.full()) { epoch++; memo.clear(); res.clear(); }
    }
    return r;
}

static u32 blank(int l) { return l ? join(blank(l - 1), blank(l - 1)) : 0; }

static string text(u128 n) {
    string s;
    do s.insert(s.begin(), '0' + (int)(n % 10)); while (n /= 10);
    return s;
}

struct Tree { u32 t; int h; };
// put a tree next to the head, which stands at block `pos`, and join halves of larger trees
static void push(vector<Tree> &side, Tree e, long pos, bool left) {
    while (!side.empty() && side.back().h == e.h && (pos & ((2l << e.h) - 1)) == 0) {
        e.t = left ? join(side.back().t, e.t) : join(e.t, side.back().t);
        e.h++;
        side.pop_back();
    }
    side.push_back(e);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: sharedtape MACHINE SECONDS [K=16] [LG=24]\n"); return 2; }
    string m = argv[1];
    double limit = atof(argv[2]);
    if (argc > 3) K = atoi(argv[3]);
    int lg = argc > 4 ? atoi(argv[4]) : 24;
    for (size_t i = 0; 7 * i + 6 <= m.size() && i < 8; i++)
        for (int b = 0; b < 2; b++) {
            const char *q = &m[7 * i + 3 * b];
            T[i][b][0] = q[0] == '1'; T[i][b][1] = q[1] == 'R' ? 1 : -1; T[i][b][2] = q[2] == '-' ? -1 : q[2] - 'A';
        }
    nodes.init(lg);
    memo.init(lg);
    const u64 many = (1ull << lg) / 10 * 6;
    const int B = 4;  // height of the trees put on blank tape
    vector<Tree> L, R;
    long pos = 0;
    int s = 0;
    bool left = false;  // the head moves left
    u128 n = 0;
    double next = 1;
    auto t0 = chrono::steady_clock::now();
    for (u64 it = 1;; it++) {
        vector<Tree> &from = left ? L : R;
        Tree e = {0, B};
        if (from.empty()) e.t = blank(B); else { e = from.back(); from.pop_back(); }
        int ep = epoch;
        size_t before = res.size();
        Res q = cross(e.t, s, left);
        n += q.steps;
        s = q.state;
        if (s < 0) { printf("%s halts after %s steps\n", argv[1], text(n + 1).c_str()); return 0; }
        if (left == q.right) {}  // it comes back on the side where it entered
        else pos += left ? -(1l << e.h) : 1l << e.h;
        push(q.right ? L : R, {q.tree, e.h}, pos, q.right);
        left = !q.right;
        if ((it & 1023) && epoch == ep && res.size() < before + 100000) continue;
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (sec >= next && sec < limit) { printf("  %.0f s: %.4g steps\n", sec, (double)n); fflush(stdout); while (next <= sec) next *= 2; }
        if (sec >= limit) { printf("%s %s steps in %.1f s\n", argv[1], text(n).c_str(), sec); return 0; }
        if (nodes.n > many || memo.n > many || node.size() > 4 * many) {  // keep only the trees in use
            vector<Pair> old;
            old.swap(node);
            vector<u32> moved(old.size(), 0);
            res.clear(); nodes.clear(); memo.clear(); epoch++;
            function<u32(u32)> copy = [&](u32 x) -> u32 {
                if (x < LEAF) return x;
                if (!moved[x - LEAF]) { u32 a = copy(old[x - LEAF].a), b = copy(old[x - LEAF].b); moved[x - LEAF] = join(a, b); }
                return moved[x - LEAF];
            };
            for (Tree &e : L) e.t = copy(e.t);
            for (Tree &e : R) e.t = copy(e.t);
        }
    }
}
