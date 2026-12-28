// The machine on two lists (lean/ListMachine.lean: `next`), run from blank tape, with repeated words kept as powers.
//   g++ -O2 -std=c++17 -o zones c/zones.cpp && ./zones R 60          60 seconds
//   ./zones R 0 100000 dump                                          stop at that visit to the left end and print the letters
//   ./zones R 3000 0 state.txt                                       start from state.txt if it is there, save to it every minute
// Both lists are stacks.  An item is one entry (a run length on the left, a letter on the right) or a power w^n of a word.
// Between the irregular zones the tape is a few powers, and a trip crosses w^n in one move if after k copies of w it is in the state it was in.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <ctime>
#include <map>
#include <string>
#include <vector>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef std::vector<int> Word;                      // first entry = nearest to the head
enum { A, B, C, E, F4, F5, F6 };                    // trips to the right
enum { lA, lB, lD, lD3 };                           // trips to the left
static bool L;
static const int right[2][7][2] = {{{4, 28}, {2, 4}, {14, 6}, {8, 2}, {0, 4}, {18, 4}, {0, 4}},
                                   {{4, 28}, {2, 4}, {14, 2}, {2, 2}, {0, 4}, {18, 4}, {0, 4}}};
struct Cross { signed char known = 0; int k = 0, out = -1; u64 mul = 0, cost = 0; };
static const int MM = 64, KEYS = 7 * MM + 4;
static std::vector<Word> W;
static std::map<Word, int> ids;
static std::vector<std::vector<Cross>> X;
static int intern(const Word &w) {
    auto f = ids.find(w);
    if (f != ids.end()) return f->second;
    int id = W.size();
    W.push_back(w), ids[w] = id, X.emplace_back(KEYS);
    return id;
}
struct Item { int w, v; u64 n; };                   // w < 0: the entry v, n = entries since the last power; else the word w, n times
struct Stack {
    std::vector<Item> a;
    bool empty() const { return a.empty(); }
    void put(int v) {
        u64 c = 1;
        if (!a.empty() && a.back().w < 0) c = a.back().n + 1;
        a.push_back({-1, v, c});
        size_t s = a.size();
        if (c < s) {                                // there is a power below; do the entries on it make one more copy?
            const Word &w = W[a[s - c - 1].w];
            if (w.size() == c) {
                for (size_t i = 0; i < c; i++) if (a[s - 1 - i].v != w[i]) return;
                a.resize(s - c), a.back().n++;
            }
        }
    }
    void power(int id, u64 n) {
        if (!n) return;
        const Word w = W[id];
        size_t p = w.size();
        while (a.size() >= p && a.back().w < 0 && a.back().n >= p) {   // copies below that are written out
            size_t s = a.size(), i = 0;
            while (i < p && a[s - 1 - i].v == w[i]) i++;
            if (i < p) break;
            a.resize(s - p), n++;
        }
        if (!a.empty() && a.back().w == id) { a.back().n += n; return; }
        size_t c = !a.empty() && a.back().w < 0 ? a.back().n : 0, s = a.size();
        if (c && c < p && c < s && W[a[s - c - 1].w].size() == p) {    // w^n c v^m with v a rotation of w: w^(n+m) c
            const Word &v = W[a[s - c - 1].w];
            bool ok = true;
            for (size_t i = 0; i < c && ok; i++) ok = a[s - 1 - i].v == w[i];
            for (size_t i = 0; i < p && ok; i++) ok = v[i] == w[(c + i) % p];
            if (ok) {
                u64 m = a[s - c - 1].n;
                a.resize(s - c - 1);
                for (size_t i = c; i--;) put(w[i]);
                power(id, n + m);
                return;
            }
        }
        a.push_back({id, 0, n});
    }
    int pop() {
        Item t = a.back();
        if (t.w < 0) { a.pop_back(); return t.v; }
        const Word &w = W[t.w];
        if (--a.back().n == 0) a.pop_back();
        u64 c = !a.empty() && a.back().w < 0 ? a.back().n : 0;
        for (size_t i = w.size() - 1; i > 0; i--) a.push_back({-1, w[i], ++c});
        return w[0];
    }
};
static Stack R, Lr;
static u128 steps;
static u64 rules, visits, rightEnd[7], blockless, leftEnd[4];

// One entry read by a trip to the right; true if the trip turns.  `run` takes the runs written.
template <class T> static inline bool goRight(int &s, int &m, int b, u64 &cost, T run, int &turn) {
    cost += right[!L][s][b];
    switch (2 * s + b) {
    case 2 * A: s = F6; break;
    case 2 * A + 1: s = F4; break;
    case 2 * B: case 2 * B + 1: if (!L) run(m + 2), m = 0; s = b ? A : E; break;
    case 2 * C: if (L) run(m + 2), m = 0; s = B; break;
    case 2 * C + 1: if (L) m += 3, s = B; else m += 1, s = E; break;
    case 2 * E: m += 3, s = F5; break;
    case 2 * E + 1: m += 2, s = A; break;
    case 2 * F4: turn = 1; return true;
    case 2 * F4 + 1: run(m + 1), run(2), m = 0, s = C; break;
    case 2 * F5: run(m + 1), m = 0, s = C; break;
    case 2 * F5 + 1: m += 2, s = C; break;
    case 2 * F6: turn = 2; return true;
    case 2 * F6 + 1: run(m + 4), m = 0, s = C; break;
    }
    return false;
}
// One run read by a trip to the left; false if the trip turns or needs more than this run (nothing is done then).
template <class T> static inline bool goLeft(int &s, int k, u64 &cost, T put) {
    auto bs = [&](int j) { while (j-- > 0) put(1); };
    if (s == lA) {
        int j = (k - 1) / 2;
        bs(j), cost += 18 * j + 3 + k % 2;
        if (k % 2) put(0); else s = lD;
    } else if (s == lB && k == 1) bs(2), s = lD, cost += 2;
    else if (s == lB) {
        int j = (k - 2) / 2;
        bs(j + 3), cost += 18 * j + 21 - k % 2;
        if (k % 2) s = lD; else put(0), s = lA;
    } else if (k == 1 && s == lD) s = lB, cost += 38;
    else if (k == 2) {
        if (s == lD) put(0), put(0), put(1); else put(0), put(1), put(0), put(1);
        s = lA, cost += 5;
    } else if (k == 3) {
        put(0);
        if (s == lD3) put(1);
        s = lD3, cost += 4;
    } else return false;
    return true;
}
static const Cross &cross(int id, bool left, int s, int m) {
    int key = left ? 7 * MM + s : s * MM + m;
    Cross &c = X[id][key];
    if (c.known) return c;
    c.known = 1;
    Word w = W[id], out;
    int s1 = s, m1 = m, turn = 0;
    u64 cost = 0;
    for (int k = 1; k <= 8; k++) {
        for (int e : w) {
            if (left) { if (!goLeft(s1, e, cost, [&](int x) { out.push_back(x); })) return c; }
            else if (goRight(s1, m1, e, cost, [&](int x) { out.push_back(x); }, turn)) return c;
        }
        if (s1 != s || m1 != m) continue;
        Word o(out.rbegin(), out.rend());           // the last one written is the nearest
        size_t n = o.size(), p = 1;
        for (; p < n; p++) if (n % p == 0) { size_t i = p; while (i < n && o[i] == o[i - p]) i++; if (i == n) break; }
        int id2 = -1;
        u64 mul = 0;
        if (n) mul = n / p, o.resize(p), id2 = intern(o);
        Cross &d = X[id][key];
        d.k = k, d.out = id2, d.mul = mul, d.cost = cost;
        return d;
    }
    return X[id][key];
}
static bool blockThere() {                          // the list begins at the far end with the runs 1, 2, 1, 2
    Word f;
    for (auto &t : Lr.a) {
        if (t.w < 0) f.push_back(t.v);
        else for (u64 c = 0; c < t.n && f.size() < 4; c++) for (size_t i = W[t.w].size(); i--;) f.push_back(W[t.w][i]);
        if (f.size() >= 4) break;
    }
    return f.size() >= 4 && f[0] == 1 && f[1] == 2 && f[2] == 1 && f[3] == 2;
}
// Looks for repeated words among the written-out letters.
static void compact(Stack &S) {
    std::vector<Item> a;
    a.swap(S.a);
    size_t i = 0;
    while (i < a.size()) {                          // from the bottom
        if (a[i].w >= 0) { S.power(a[i].w, a[i].n); i++; continue; }
        size_t j = i;
        while (j < a.size() && a[j].w < 0) j++;
        size_t n = j - i, x = 0;
        while (x < n) {
            size_t bp = 0, bl = 0;
            for (size_t p = 1; p <= 512 && x + 3 * p <= n; p++) {
                size_t y = x + p;
                while (y < n && a[i + y].v == a[i + y - p].v) y++;
                if (y - x >= 3 * p && y - x >= 48 && y - x > bl + bl / 4) bl = y - x, bp = p;
            }
            if (bp) {
                Word w(bp);
                u64 c = bl / bp;
                for (size_t q = 0; q < bp; q++) w[q] = a[i + x + bp - 1 - q].v;
                S.power(intern(w), c), x += c * bp;
            } else S.put(a[i + x].v), x++;
        }
        i = j;
    }
}
static std::string dec(u128 x) { std::string s; do s.insert(s.begin(), '0' + (int)(x % 10)), x /= 10; while (x); return s; }
static void save(const char *f) {
    std::string t = std::string(f) + ".tmp";
    FILE *o = fopen(t.c_str(), "w");
    fprintf(o, "%s %llu %llu %llu\n", dec(steps).c_str(), visits, rules, blockless);
    for (u64 x : rightEnd) fprintf(o, "%llu ", x);
    fprintf(o, "%zu\n", R.a.size());
    for (auto &t : R.a) {
        if (t.w < 0) fprintf(o, "0 %d\n", t.v);
        else { fprintf(o, "%llu ", t.n); for (int x : W[t.w]) fputc('0' + x, o); fputc('\n', o); }
    }
    fclose(o), rename(t.c_str(), f);
}
static bool load(const char *f) {
    FILE *o = fopen(f, "r");
    if (!o) return false;
    char b[4096];
    size_t n;
    if (fscanf(o, "%4000s %llu %llu %llu", b, &visits, &rules, &blockless) != 4) exit(1);
    steps = 0;
    for (char *p = b; *p; p++) steps = steps * 10 + (*p - '0');
    for (u64 &x : rightEnd) if (fscanf(o, "%llu", &x) != 1) exit(1);
    if (fscanf(o, "%zu", &n) != 1) exit(1);
    R.a.clear(), Lr.a.clear();
    while (n--) {
        u64 c;
        if (fscanf(o, "%llu %4000s", &c, b) != 2) exit(1);
        if (!c) R.put(b[0] - '0');
        else { Word w; for (char *p = b; *p; p++) w.push_back(*p - '0'); R.power(intern(w), c); }
    }
    fclose(o);
    return true;
}
static void line(const char *what) {
    u128 n = 0;
    for (auto &t : R.a) n += t.w < 0 ? 1 : (u128)t.n * W[t.w].size();
    printf("%s: %.4Le steps, %llu visits, %s letters in %zu items, %llu moves, %zu words; right end", what, (long double)steps, visits, dec(n).c_str(), R.a.size(), rules, W.size());
    for (u64 x : rightEnd) printf(" %llu", x);
    printf(", without the block %llu\n", blockless);
    fflush(stdout);
}
int main(int argc, char **argv) {
    if (argc < 3) return puts("usage: zones L|R SECONDS [VISITS [dump|FILE]]"), 1;
    L = argv[1][0] == 'L';
    int secs = atoi(argv[2]);
    u64 stop = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    bool dump = argc > 4 && !strcmp(argv[4], "dump");
    const char *file = argc > 4 && !dump ? argv[4] : 0;
    time_t t0 = time(0), ts = t0;
    int s = lA, m = 0;
    bool left = true;
    if (!(file && load(file))) steps = L ? 80 : 74, Lr.put(1), Lr.put(2), Lr.put(2), R.put(0), R.put(1);
    else printf("goes on\n");
    size_t lim = 300;
    long double next = 1e9;
    auto run = [&](int k) { Lr.put(k); };
    auto put = [&](int b) { R.put(b); };
    for (;; rules++) {
        if (left) {
            if (Lr.empty()) {
                visits++, leftEnd[s]++;
                if (R.a.size() > lim) compact(R), lim = 2 * R.a.size() + 300;
                if (stop && visits == stop) break;
                if ((visits & 1023) == 0) {
                    time_t t = time(0);
                    if ((long double)steps > next) { line("so far"); while (next < (long double)steps) next *= 10; }
                    if (secs && t - t0 >= secs) break;
                    if (file && t - ts >= 60) save(file), ts = t;
                }
                if (s == lA) s = F5, m = 0, steps += L ? 11 : 5;
                else if (s == lB) run(1), s = A, m = 3, steps += L ? 42 : 30;
                else { line("HALT"); return 0; }
                left = false;
                continue;
            }
            Item &t = Lr.a.back();
            if (t.w >= 0 && t.n > 1) {
                const Cross c = cross(t.w, true, s, 0);
                if (c.k && t.n >= (u64)c.k) {
                    u64 q = t.n / c.k;
                    if (!(t.n -= q * c.k)) Lr.a.pop_back();
                    steps += (u128)c.cost * q;
                    if (c.out >= 0) R.power(c.out, q * c.mul);
                    continue;
                }
            }
            int k = Lr.pop();
            u64 cost = 0;
            if (goLeft(s, k, cost, put)) { steps += cost; continue; }
            if (k == 1) {                           // D3 at a run of 1: three 1s join the next run
                if (!Lr.empty()) { int x = Lr.pop(); run(x + 3); } else run(3);
                if (L) run(2);
                m = 0, s = B, left = false, steps += 28;
            } else run(k - 3), run(2), m = 0, steps += s == lD ? 30 : 36, s = s == lD ? E : F6, left = false;
        } else if (R.empty()) {
            rightEnd[s]++;
            if (!blockThere() && steps > 20000) blockless++, line("at the right end without the block");
            switch (s) {
            case A: run(m + 1), run(2), m = 2, steps += 60; break;
            case B: if (L) m += 2; else run(m + 2), m = 2; steps += 25; break;
            case C: m += 2, steps += 24; break;
            case E:
                if (!L) { line("E at the right end: runs to the right for ever"); return 0; }
                m += 5, steps += 30; break;
            case F4: run(m + 1), m = 2, steps += 13; break;
            case F5: run(m + 1), run(2), m = 2, steps += 61; break;
            case F6: m += 4, steps += 13; break;
            }
            run(m), put(0), put(1), s = lA, left = true;
        } else {
            Item &t = R.a.back();
            if (t.w >= 0 && t.n > 1 && m < MM) {
                const Cross c = cross(t.w, false, s, m);
                if (c.k && t.n >= (u64)c.k) {
                    u64 q = t.n / c.k;
                    if (!(t.n -= q * c.k)) R.a.pop_back();
                    steps += (u128)c.cost * q;
                    if (c.out >= 0) Lr.power(c.out, q * c.mul);
                    continue;
                }
            }
            u64 cost = 0;
            int turn = 0;
            if (goRight(s, m, R.pop(), cost, run, turn)) {
                if (turn == 1) put(1), run(m + 1), s = lD, cost += 12; else run(m + 1), s = lB, cost += 28;
                left = true;
            }
            steps += cost;
        }
    }
    if (file) save(file);
    line("stopped");
    if (dump) {
        printf("%s ", dec(steps).c_str());
        for (size_t i = R.a.size(); i--;) {
            Item t = R.a[i];
            if (t.w < 0) putchar("ab"[t.v]); else while (t.n--) for (int x : W[t.w]) putchar("ab"[x]);
        }
        puts("");
    }
}
