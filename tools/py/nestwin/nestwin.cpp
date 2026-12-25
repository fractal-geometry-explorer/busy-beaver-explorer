// nestwin: exact accelerated run of a two-symbol machine with a window that grows around its busiest cell.
//
// The window R_0 is the busiest cell (the pivot); R_n is R_(n-1) and one more cell on its left or right.  An entry of
// the table says: with these cells in R_n, entering on this side in this state, the head leaves on that side in that
// state after so many steps, and these are the cells then.  It is built from entries of R_(n-1) and steps on the new
// cell, and kept (window contents are shared as nodes: the node of R_(n-1) and the new cell).  Two counters on the
// two sides of the pivot then cost a few entries per level instead of 2^level steps.
//
// The order in which cells join decides everything: a cell that is visited more often has to join earlier.  So the
// visits are counted, first in a sample of plain steps, and later, each time all counted cells are in, in a new sample
// in which the window moves in one piece and the cells outside it are simulated one by one.  When one step of the
// window needs more than --budget new entries, the pattern has changed: the window is dropped and a new pivot chosen.
// The order is only a matter of speed.  Every entry is a real run of the machine, so any order gives the same tape.
//
//   nestwin MACHINE [--seconds S] [--digits D] [--ck FILE] [-v]     run (from FILE if it exists; saved there)
//   nestwin MACHINE --check N                                       N windows of random budgets against plain steps
//   nestwin MACHINE --compare FILE                                  run to the exact step of FILE (the format of
//        chain2x's state.txt, also written by --ck) and compare every cell, the head and the state
//   tuning: --budget B (new entries per move), --vis V and --ent E (cells and window moves in a sample), --sample P
// Build: g++ -O2 -std=c++17 -DNW=64 -o nestwin nestwin.cpp -lpthread   (steps below 2^(64 NW); overflow stops the run)
// Exit code 2: the machine halted.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <pthread.h>
#include <string>
#include <sys/time.h>
#include <vector>
typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;
#ifndef NW
#define NW 24
#endif
struct Big {
    u64 w[NW];
    Big() {
        memset(w, 0, sizeof w);
    }
    Big(u64 x) {
        memset(w, 0, sizeof w);
        w[0] = x;
    }
    void operator+=(const Big &o) {
        u64 c = 0;
        for (int i = 0; i < NW; i++) {
            u128 s = (u128)w[i] + o.w[i] + c;
            w[i] = (u64)s;
            c = (u64)(s >> 64);
        }
        if (c) {
            fprintf(stderr, "step count overflow: recompile with a larger NW\n");
            exit(4);
        }
    }
    void operator+=(u64 x) {
        for (int i = 0; i < NW && x; i++) {
            u128 s = (u128)w[i] + x;
            w[i] = (u64)s;
            x = (u64)(s >> 64);
        }
    }
    int top() const {
        int i = NW - 1;
        while (i > 0 && !w[i])
            i--;
        return i;
    }
    double lg() const {
        int i = top();
        long double v = 0;
        for (int k = i; k >= 0 && k > i - 3; k--)
            v += ldexpl((long double)w[k], 64 * (k - i));
        return v > 0 ? (double)(log10l(v) + i * 64 * log10l(2.0L)) : 0;
    }
    bool operator<(const Big &o) const {
        for (int i = NW - 1; i >= 0; i--)
            if (w[i] != o.w[i])
                return w[i] < o.w[i];
        return false;
    }
    std::string dec() const {
        Big a = *this;
        std::string s;
        bool nz = true;
        while (nz) {
            u64 r = 0;
            nz = false;
            for (int i = NW - 1; i >= 0; i--) {
                u128 v = ((u128)r << 64) | a.w[i];
                a.w[i] = (u64)(v / 1000000000000000000ULL);
                r = (u64)(v % 1000000000000000000ULL);
                if (a.w[i])
                    nz = true;
            }
            char b[24];
            snprintf(b, 24, nz ? "%018llu" : "%llu", (unsigned long long)r);
            s = b + s;
        }
        return s;
    }
};
static int Wr[6][2], Mv[6][2], Nq[6][2];
static double now() {
    timeval t;
    gettimeofday(&t, 0);
    return t.tv_sec + t.tv_usec * 1e-6;
}
// the whole tape
static std::vector<char> tape;
static long head;
static int st;
static Big T;
static bool halted = false;
static long org; // org: the start cell
static void room() {
    if (head < 1000 || head > (long)tape.size() - 1000) {
        size_t n = tape.size();
        std::vector<char> t(3 * n, 0);
        std::copy(tape.begin(), tape.end(), t.begin() + n);
        tape.swap(t);
        head += n;
        org += n;
    }
}
// one session: regions R_0 (the pivot cell), R_n = R_(n-1) and the cell cellpos[n] on side side[n]
static std::vector<char> side;
static std::vector<long> cellpos;
struct Node {
    u32 sub;
    u32 lev;
}; // lev*2+bit
static std::vector<Node> nodes;
static std::vector<u32> nh;
static u64 nmask;
static inline u64 mix(u64 x) {
    x ^= x >> 32;
    x *= 0xd6e8feb86659fd93ULL;
    x ^= x >> 32;
    x *= 0xd6e8feb86659fd93ULL;
    x ^= x >> 32;
    return x;
}
static u32 mk(u32 lev, u32 sub, int bit) {
    u32 l = lev * 2 + bit;
    if (nodes.size() * 2 > nmask) {
        nmask = nmask * 2 + 1;
        nh.assign(nmask + 1, 0);
        for (u32 i = 1; i < nodes.size(); i++) {
            u64 h = mix((u64)nodes[i].sub << 32 | nodes[i].lev) & nmask;
            while (nh[h])
                h = (h + 1) & nmask;
            nh[h] = i;
        }
    }
    u64 h = mix((u64)sub << 32 | l) & nmask;
    while (nh[h]) {
        Node &n = nodes[nh[h]];
        if (n.sub == sub && n.lev == l)
            return nh[h];
        h = (h + 1) & nmask;
    }
    nodes.push_back({sub, l});
    nh[h] = nodes.size() - 1;
    return nodes.size() - 1;
}
struct Res {
    u32 node;
    char exit, q, halt;
    Big steps;
};
static std::vector<u64> mkey;
static std::vector<u32> mval;
static u64 mmask, mcount;
static std::vector<Res> res;
static u64 misses, budget, useful;
struct Out {};
static u32 oracle(u32 node, int e, int q); // index into res: run from the entry on side e until the head leaves
static void loop(Res &r, u32 lev, u32 sub, int bit, bool onx, int e, int q) { // r.steps accumulates
    int s = side[lev];
    for (;;) {
        if (onx) {
            if (Nq[q][bit] < 0) {
                r.halt = 1;
                r.q = q;
                r.node = mk(lev, sub, bit);
                r.exit = s;
                return;
            }
            int b = bit;
            bit = Wr[q][b];
            int d = Mv[q][b];
            q = Nq[q][b];
            r.steps += (u64)1;
            if (d == s) {
                r.node = mk(lev, sub, bit);
                r.exit = s;
                r.q = q;
                r.halt = 0;
                return;
            }
            onx = false;
            e = s;
        } else {
            u32 k = oracle(sub, e, q);
            const Res &o = res[k];
            r.steps += o.steps;
            sub = o.node;
            q = o.q;
            if (o.halt) {
                r.halt = 1;
                r.q = q;
                r.node = mk(lev, sub, bit);
                r.exit = o.exit;
                return;
            }
            if (o.exit == s)
                onx = true;
            else {
                r.node = mk(lev, sub, bit);
                r.exit = o.exit;
                r.q = q;
                r.halt = 0;
                return;
            }
        }
    }
}
static u32 oracle(u32 node, int e, int q) {
    u64 key = ((u64)node << 4 | (u64)e << 3 | q) + 1;
    u64 h = mix(key) & mmask;
    while (mkey[h]) {
        if (mkey[h] == key)
            return mval[h];
        h = (h + 1) & mmask;
    }
    if (++misses > budget)
        throw Out();
    Node n = nodes[node];
    Res r;
    r.halt = 0;
    u32 lev = n.lev >> 1;
    int bit = n.lev & 1;
    if (lev == 0) {
        if (Nq[q][bit] < 0) {
            r.node = node;
            r.halt = 1;
            r.q = q;
            r.exit = 0;
        } else {
            r.node = mk(0, 0, Wr[q][bit]);
            r.exit = Mv[q][bit];
            r.q = Nq[q][bit];
            r.steps += (u64)1;
        }
    } else
        loop(r, lev, n.sub, bit, e == side[lev], e, q);
    res.push_back(r);
    u32 v = res.size() - 1;
    mcount++;
    if (mcount * 2 > mmask) {
        std::vector<u64> ok;
        std::vector<u32> ov;
        ok.swap(mkey);
        ov.swap(mval);
        mmask = mmask * 2 + 1;
        mkey.assign(mmask + 1, 0);
        mval.assign(mmask + 1, 0);
        for (size_t i = 0; i < ok.size(); i++)
            if (ok[i]) {
                u64 g = mix(ok[i]) & mmask;
                while (mkey[g])
                    g = (g + 1) & mmask;
                mkey[g] = ok[i];
                mval[g] = ov[i];
            }
    }
    h = mix(key) & mmask;
    while (mkey[h])
        h = (h + 1) & mmask;
    mkey[h] = key;
    mval[h] = v;
    return v;
}
static void writeback(u32 node) {
    for (;;) {
        Node n = nodes[node];
        tape[cellpos[n.lev >> 1]] = n.lev & 1;
        if (!(n.lev >> 1))
            break;
        node = n.sub;
    }
}
static Big stopT;
static bool exact = false, tooFar = false; // exact: never go past step stopT
static bool past(const Big &d) {
    if (!exact)
        return false;
    Big a = T;
    a += d;
    tooFar = stopT < a;
    return tooFar;
}
static double t0, tstop;
static int verbose = 0;
static std::vector<u32> cnt;
static long pivot;
static u64 plain(u64 n) {
    u64 i = 0;
    if (exact && past(Big(n))) {
        u64 lo = 0, hi = n;
        while (lo < hi) {
            u64 m = (lo + hi + 1) / 2;
            if (past(Big(m)))
                hi = m - 1;
            else
                lo = m;
        }
        n = lo;
    }
    for (; i < n; i++) {
        if (head < 4 || head > (long)tape.size() - 5)
            break;
        int b = tape[head];
        if (Nq[st][b] < 0) {
            halted = true;
            break;
        }
        cnt[head]++;
        tape[head] = Wr[st][b];
        int q = st;
        head += Mv[q][b] ? 1 : -1;
        st = Nq[q][b];
    }
    T += i;
    return i;
}
static u64 smp = 200000;
static void sample(u64 n) {
    cnt.assign(tape.size(), 0);
    plain(n);
    if (halted)
        return;
    pivot = std::max_element(cnt.begin(), cnt.end()) - cnt.begin();
}
static u64 M_ent = 16, M_vis = 3000, M_max = 3000000;
static long session(u64 bud) {
    nodes.assign(1, {0, 0});
    nmask = (1 << 16) - 1;
    nh.assign(nmask + 1, 0);
    mmask = (1 << 16) - 1;
    mkey.assign(mmask + 1, 0);
    mval.assign(mmask + 1, 0);
    mcount = 0;
    res.clear();
    misses = 0;
    useful = 0;
    side.assign(1, 0);
    cellpos.assign(1, pivot);
    budget = bud;
    long lo = pivot, hi = pivot;
    u32 node = mk(0, 0, tape[pivot]);
    u32 lev = 0;
    if (head == pivot) {
        int b = tape[head];
        if (Nq[st][b] < 0) {
            halted = true;
            return 0;
        }
        T += (u64)1;
        node = mk(0, 0, Wr[st][b]);
        head += Mv[st][b] ? 1 : -1;
        st = Nq[st][b];
    }
    double thr = 8;
    for (;;) {
        // cells join in the order of their visit counts (running minimum outwards), down to `thr` visits
        double ml = 1e18, mr = 1e18;
        long added = 0;
        for (;;) {
            if (lo < 8 || hi > (long)tape.size() - 9) {
                writeback(node);
                return lev;
            }
            double a = std::min(ml, (double)cnt[lo - 1]), c = std::min(mr, (double)cnt[hi + 1]);
            if (std::max(a, c) < thr && added)
                break;
            int s = c >= a;
            if (s)
                mr = c;
            else
                ml = a;
            long x = s ? ++hi : --lo;
            lev++;
            added++;
            side.push_back(s);
            cellpos.push_back(x);
            int bit = tape[x];
            if (x != head) {
                node = mk(lev, node, bit);
                continue;
            }
            Res n;
            n.halt = 0;
            try {
                loop(n, lev, node, bit, true, 0, st);
            } catch (Out &) {
                writeback(node);
                return lev;
            }
            if (past(n.steps)) {
                writeback(node);
                return lev;
            }
            T += n.steps;
            useful = misses;
            budget = misses + bud;
            st = n.q;
            node = n.node;
            if (n.halt) {
                writeback(node);
                halted = true;
                return lev;
            }
            head = n.exit ? hi + 1 : lo - 1;
        }
        // the next sample: the region in one piece, the cells outside one by one
        std::fill(cnt.begin(), cnt.end(), 0);
        u64 vis = 0, ent = 0;
        while (vis < M_vis || ent < M_ent || (head >= lo && head <= hi)) {
            if (head < lo || head > hi) {
                if (head < 8 || head > (long)tape.size() - 9) {
                    writeback(node);
                    return lev;
                }
                int b = tape[head];
                if (past(Big(1))) {
                    writeback(node);
                    return lev;
                }
                if (Nq[st][b] < 0) {
                    halted = true;
                    writeback(node);
                    return lev;
                }
                cnt[head]++;
                vis++;
                tape[head] = Wr[st][b];
                int q = st;
                head += Mv[q][b] ? 1 : -1;
                st = Nq[q][b];
                T += (u64)1;
                if (vis > M_max) {
                    writeback(node);
                    return lev;
                }
            } else {
                u32 k;
                int e = head == lo ? 0 : 1;
                try {
                    k = oracle(node, e, st);
                } catch (Out &) {
                    writeback(node);
                    return lev;
                }
                const Res &r = res[k];
                if (past(r.steps)) {
                    writeback(node);
                    return lev;
                }
                T += r.steps;
                node = r.node;
                st = r.q;
                ent++;
                useful = misses;
                budget = misses + bud;
                if (r.halt) {
                    writeback(node);
                    halted = true;
                    return lev;
                }
                head = r.exit ? hi + 1 : lo - 1;
                if (!(T < stopT) || now() > tstop) {
                    writeback(node);
                    return lev;
                }
            }
        }
    }
}
static void info(const char *w, u64 bud) {
    long a = 0, b = tape.size() - 1;
    while (a < b && !tape[a])
        a++;
    while (b > a && !tape[b])
        b--;
    printf("%7.1f s: 10^%.2f steps, %ld cells, head at %ld, pivot %ld, state %c, %s regions %zu, useful %llu, budget "
           "%llu\n",
           now() - t0, T.lg(), b - a + 1, head - a, pivot - a, 'A' + st, w, side.size(), (unsigned long long)useful,
           (unsigned long long)bud);
    fflush(stdout);
}
static const char *ck = 0;
static std::string machine;
struct State {
    std::string m;
    bool mirror = false;
    Big t;
    long h = 0;
    int q = 0;
    std::vector<long> ones;
};
static bool read_state(const char *file, State &S) {
    FILE *f = fopen(file, "r");
    if (!f)
        return false;
    std::string l;
    int c = 0;
    bool tapeline = false;
    while (c != EOF && !tapeline) {
        l.clear();
        while ((c = fgetc(f)) != EOF && c != '\n')
            l += (char)c;
        char k[32];
        int p;
        if (sscanf(l.c_str(), "%31s%n", k, &p) != 1)
            continue;
        const char *r = l.c_str() + p;
        std::string K = k;
        if (K == "m") {
            while (*r == ' ')
                r++;
            S.m = r;
        } else if (K == "mirror")
            S.mirror = atoi(r);
        else if (K == "h")
            S.h = atol(r);
        else if (K == "q")
            S.q = atoi(r);
        else if (K == "t") {
            while (*r == ' ')
                r++;
            for (; *r; r++) {
                Big a;
                for (int i = 0; i < 10; i++)
                    a += S.t;
                a += (u64)(*r - '0');
                S.t = a;
            }
        } else if (K == "tape") {
            char *e;
            long n = strtol(r, &e, 10);
            for (long i = 0; i < n; i++)
                S.ones.push_back(strtol(e, &e, 10));
            tapeline = true;
        }
    }
    fclose(f);
    return tapeline;
}
static void save() {
    if (!ck)
        return;
    std::string p = std::string(ck) + ".tmp";
    FILE *f = fopen(p.c_str(), "w");
    long n = 0;
    for (char x : tape)
        n += x;
    fprintf(f, "m %s\nmirror 0\nt %s\nh %ld\nq %d\ntape %ld", machine.c_str(), T.dec().c_str(), head - org, st, n);
    for (size_t i = 0; i < tape.size(); i++)
        if (tape[i])
            fprintf(f, " %ld", (long)i - org);
    fprintf(f, "\n");
    fclose(f);
    rename(p.c_str(), ck);
}
static bool load() {
    State S;
    if (!ck || !read_state(ck, S))
        return false;
    if (S.m != machine) {
        fprintf(stderr, "%s is for another machine\n", ck);
        exit(1);
    }
    long w = 1 << 13;
    w = std::max(w, labs(S.h) + 4096);
    for (long x : S.ones)
        w = std::max(w, labs(x) + 4096);
    tape.assign(2 * w + 1, 0);
    org = w;
    for (long x : S.ones)
        tape[org + x] = 1;
    head = org + S.h;
    st = S.q;
    T = S.t;
    return true;
}
static int compare(const char *file,
                   u64 bud) { // run to the step of a chain2x state.txt: the same tape, head and state?
    State S;
    if (!read_state(file, S) || S.m != machine) {
        fprintf(stderr, "%s: no state of this machine\n", file);
        return 1;
    }
    bool mir = S.mirror;
    long h = S.h;
    int q = S.q;
    std::vector<long> &ones = S.ones;
    stopT = S.t;
    exact = true;
    u64 b = bud, first = smp / 4; // another first sample than in a normal run, so other windows
    smp = first;
    double last = now();
    while (T < stopT && !halted) {
        double l = T.lg();
        room();
        sample(smp);
        if (halted || !(T < stopT))
            break;
        tooFar = false;
        session(b);
        bool poor = !tooFar && T.lg() - l < 0.003; // the end of a window at the wanted step is no failure
        b = poor ? std::min<u64>(b * 2, 40000000) : std::max(bud, b / 4);
        smp = poor ? std::min<u64>(smp * 2, 50000000) : std::max<u64>(first, smp / 2);
        if (now() - last > 10) {
            info("", b);
            last = now();
        }
    }
    if (halted) {
        printf("halted before that step\n");
        return 1;
    }
    std::vector<char> w(tape.size(), 0);
    for (long x : ones)
        w[org + (mir ? -x : x)] = 1;
    bool ok = w == tape && head == org + (mir ? -h : h) && st == q;
    printf("at step 10^%.2f = %s: %s (%zu ones on the tape)\n", T.lg(), T.dec().c_str(),
           ok ? "THE SAME tape, head and state" : "DIFFERENT", ones.size());
    return !ok;
}
static int Argc;
static char **Argv;
static void *go(void *) {
    const char *m = Argv[1];
    machine = m;
    for (int i = 0; i < 6; i++)
        for (int b = 0; b < 2; b++) {
            const char *y = m + 7 * i + 3 * b;
            Wr[i][b] = y[0] == '1';
            Mv[i][b] = y[1] == 'R';
            Nq[i][b] = y[2] == '-' ? -1 : y[2] - 'A';
        }
    double secs = 60, digits = 1e9;
    long cmp = 0;
    const char *cf = 0;
    u64 bud = 30000;
    for (int i = 2; i < Argc; i++) {
        std::string a = Argv[i];
        if (a == "--seconds")
            secs = atof(Argv[++i]);
        else if (a == "--digits")
            digits = atof(Argv[++i]);
        else if (a == "--ck")
            ck = Argv[++i];
        else if (a == "--check")
            cmp = atol(Argv[++i]);
        else if (a == "--compare")
            cf = Argv[++i];
        else if (a == "--budget")
            bud = atoll(Argv[++i]);
        else if (a == "--sample")
            smp = atof(Argv[++i]);
        else if (a == "--ent")
            M_ent = atof(Argv[++i]);
        else if (a == "--vis")
            M_vis = atof(Argv[++i]);
        else if (a == "--vmax")
            M_max = atof(Argv[++i]);
        else if (a == "-v")
            verbose = 1;
    }
    t0 = now();
    tstop = t0 + secs;
    tape.assign(1 << 14, 0);
    head = 1 << 13;
    org = head;
    st = 0;
    for (int i = 0; i < NW; i++)
        stopT.w[i] = ~0ULL;
    double lim = NW * 64 * log10(2.0) - 3;
    if (digits < lim) {
        stopT = Big(1);
        double d = digits;
        for (int i = 0; i < (int)d; i++) {
            Big a;
            for (int k = 0; k < 10; k++)
                a += stopT;
            stopT = a;
        }
    }
    if (cmp) { // many short sessions against plain steps
        std::vector<char> tp(1 << 20, 0);
        long h = 1 << 19;
        int q = 0;
        u64 n = 0;
        long d = h - head;
        srand(1);
        long done = 0;
        for (long k = 0; k < cmp && !halted; k++) {
            size_t sz = tape.size();
            long h0 = head;
            (void)h0;
            u64 b = 10 + rand() % (k % 3 == 0 ? 20000 : 300);
            room();
            sample(1 + rand() % 3000);
            session(b);
            (void)sz;
            while (n < T.w[0]) {
                int b2 = tp[h];
                tp[h] = Wr[q][b2];
                int q0 = q;
                h += Mv[q0][b2] ? 1 : -1;
                q = Nq[q0][b2];
                n++;
            }
            d = h - head;
            bool ok = q == st;
            for (long i = 0; i < (long)tape.size() && ok; i++) {
                long j = i + d;
                char x = j >= 0 && j < (long)tp.size() ? tp[j] : 0;
                if (x != tape[i])
                    ok = false;
            }
            if (!ok) {
                printf("DIFFERENT after %llu steps\n", (unsigned long long)n);
                exit(1);
            }
            done++;
            if (n > 20000000000ULL)
                break;
        }
        printf("%ld stops: the same tape, head and state as plain steps, up to step %llu\n", done,
               (unsigned long long)n);
        return 0;
    }
    if (cf) {
        tstop = t0 + 1e9;
        exit(compare(cf, bud));
    }
    if (load())
        info("resumed,", 0);
    double last = 0, lsave = now();
    u64 b = bud, smp0 = smp;
    while (!halted && now() < tstop && T < stopT) {
        double l = T.lg();
        room();
        sample(smp);
        if (halted)
            break;
        session(b);
        room();
        double g = T.lg() - l;
        if (g < 0.003) {
            b = std::min<u64>(b * 2, 40000000);
            smp = std::min<u64>(smp * 2, 50000000);
        } else {
            b = std::max(bud, b / 4);
            smp = std::max<u64>(smp0, smp / 2);
        }
        if (verbose || now() - last > 10) {
            info("", b);
            last = now();
        }
        if (now() - lsave > 30) {
            save();
            lsave = now();
        }
    }
    save();
    info(halted ? "HALT," : "stopped, no halt,", b);
    if (T.lg() < 400)
        printf("steps %s\n", T.dec().c_str());
    return 0;
}
int main(int c, char **v) {
    Argc = c;
    Argv = v;
    pthread_attr_t a;
    pthread_attr_init(&a);
    pthread_attr_setstacksize(&a, 4ULL << 30);
    pthread_t t;
    if (pthread_create(&t, &a, go, 0)) {
        perror("thread");
        return 1;
    }
    pthread_join(t, 0);
    return halted ? 2 : 0;
}
