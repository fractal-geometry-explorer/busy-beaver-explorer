// Runs the table 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC from blank tape, jumping over whole rounds.
//
// usage: round_sim START ROUNDS          START is the start state; prints a line each time the rounds grow by a quarter
//        round_sim START ROUNDS check    also runs the machine cell by cell and compares the whole tape after every
//                                        jump (slow: use at most about 20,000 rounds)
//   START A: 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC   D: 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB
//         C: 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- (left and right exchanged)
// build: g++ -O2 -march=native -o round_sim round_sim.cpp      (needs BMI2 and SSE2)
//
// The jump is the theorem `round` of lean/Round.lean.  With a = 001:
//   L 1 1 D> 0 1 a^g1 1 a^g2 E 0 1 a^m   ->   L <C E' 0 1 a^(m-1),   E' = 0 a^(g1+1) 0 a^(g2+1) E
// (the head on the nearest cell of L), when g1, g2 are even, every entry `0 a^e` of the list E has e odd, the last one
// has e >= 3 (g2 >= 2 if E is empty) and m >= 1; it takes 13 + 6 g1 + 12 g2 + 12 (sum of the e) - 2 (number of
// entries) steps.  Between jumps the machine is run plainly, 16 cells at a time through a table.  While the shape
// holds, the counter m is kept as a number, and only the part of E that was touched since the last jump is read
// again, so a round costs the same however long the list is.
#include <immintrin.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

using std::string;
using std::vector;
typedef __int128 Big;

// state, cell -> written cell, moves right?, next state (-1: halt)
static const int WR[6][2] = {{1, 1}, {0, 0}, {1, 0}, {1, 0}, {1, 1}, {1, 0}};
static const int RIGHT[6][2] = {{1, 1}, {1, 0}, {0, 1}, {1, 0}, {1, 1}, {0, 0}};
static const int NEXT[6][2] = {{1, -1}, {2, 5}, {3, 4}, {2, 1}, {3, 0}, {1, 2}};
enum { A_, B_, C_, D_, E_, F_ };

static string dec(Big x) {
    string s;
    do s += char('0' + int(x % 10)); while (x /= 10);
    std::reverse(s.begin(), s.end());
    return s;
}

// One side of the tape; the top of the stack is the cell next to the head, blank below the bottom.
struct Side {
    vector<uint8_t> a = vector<uint8_t>(1 << 20);
    size_t n = 0;
    void room(size_t k) { if (n + k + 32 > a.size()) a.resize(2 * (n + k) + 64); }
    void push(int b) { room(1); a[n++] = b; }
    int pop() { return n ? a[--n] : 0; }
    int at(size_t i) const { return i < n ? a[n - 1 - i] : 0; }
};

// A pass over up to 16 cells in one direction.  It stops before a turn, before a halt, and where a jump may be
// possible: state D on a 0 with 1 1 behind it and a 1 in front.
struct Pass { uint16_t out; uint8_t len, state; };
static Pass PASS[2][6][1 << 16];  // cell behind the head, state, the 16 cells ahead (nearest in the top bit)

static void make_table() {
    for (int behind = 0; behind < 2; behind++) for (int q0 = 0; q0 < 6; q0++) for (int w = 0; w < 1 << 16; w++) {
        int q = q0, k = 0, out = 0, dir = -1;
        for (; k < 16; k++) {
            int x = w >> (15 - k) & 1;
            if (NEXT[q][x] < 0) break;
            if (dir < 0) dir = RIGHT[q][x];
            if (RIGHT[q][x] != dir) break;
            if (k && q == D_ && !x) {
                int b1 = out >> (k - 1) & 1, b2 = k > 1 ? out >> (k - 2) & 1 : behind;
                if (b1 && b2 && (k == 15 || (w >> (14 - k) & 1))) break;
            }
            out |= WR[q][x] << k;
            q = NEXT[q][x];
        }
        PASS[behind][q0][w] = {uint16_t(out), uint8_t(k), uint8_t(q)};
    }
}

struct Sim {
    Side L, R;                // R: without the counter while `split`
    int q, b = 0;             // state, cell under the head
    bool split = false;       // is the counter 0 1 a^m taken off the bottom of R?
    long long m = 0;
    vector<size_t> top;       // while split: heights in R of the tops of the entries of E, all odd, bottom first
    size_t low = 0;           // R has been untouched below this height since the last jump, split or failed reading
    size_t bad = 0;           // while not split: reading the list fails at this height until R is touched below it
    Big steps = 0;
    long long rounds = 0, looks = 0, whole = 0;

    explicit Sim(int start) : q(start) {}

    // Put the counter back under R.
    void join() {
        vector<uint8_t> t(R.a.begin(), R.a.begin() + R.n);
        R.n = 0;
        R.room(3 * m + 2 + t.size());
        for (long long i = 0; i < m; i++) { R.a[R.n++] = 1; R.a[R.n++] = 0; R.a[R.n++] = 0; }
        R.a[R.n++] = 1;
        R.a[R.n++] = 0;
        std::copy(t.begin(), t.end(), R.a.begin() + R.n);
        R.n += t.size();
        split = false;
        bad = 0;
        whole++;
    }

    // Number of words 001 downwards from height p, at most down to the bottom; p moves below them.
    long long units(size_t &p) const {
        long long k = 0;
        while (p >= 3 && !R.a[p - 1] && !R.a[p - 2] && R.a[p - 3]) p -= 3, k++;
        return k;
    }

    // Read one entry 0 a^odd downwards from height p.
    bool entry(size_t &p) const {
        if (!p || R.a[p - 1]) return false;
        p--;
        return units(p) & 1;
    }

    // While split: is E, from height p down, a list of odd entries?  Reads only what was touched.
    bool list_split(size_t p) {
        while (top.size() && top.back() > low) top.pop_back();
        vector<size_t> seen;
        size_t known = top.size() ? top.back() : 0;
        while (p > known) {
            seen.push_back(p);
            if (!entry(p)) return false;
        }
        if (p != known) return false;
        top.insert(top.end(), seen.rbegin(), seen.rend());
        return true;
    }

    // While not split: read the whole list and the counter; on success take the counter off.
    bool list_whole(size_t p, long long g2) {
        if (bad && low >= bad) return false;
        vector<size_t> seen;
        while (p >= 2 && !R.a[p - 1] && !R.a[p - 2]) {
            seen.push_back(p);
            if (!entry(p)) { bad = std::min(seen.back(), R.n); low = R.n; return false; }
        }
        size_t cut = p;
        long long count = 0;
        if (p >= 2 && !R.a[p - 1]) { p -= 2; count = units(p); } else p = 1;
        if (p || count < 1 || !(seen.size() ? seen.back() - cut >= 10 : g2 >= 2)) {
            bad = std::min(cut + 10, R.n);
            low = R.n;
            return false;
        }
        m = count;
        top.clear();
        for (size_t k = seen.size(); k--;) top.push_back(seen[k] - cut);
        memmove(&R.a[0], &R.a[cut], R.n - cut);
        R.n -= cut;
        split = true;
        return true;
    }

    // The jump, if the boundary shape is there.
    bool jump() {
        if (q != D_ || b || !R.at(0) || !L.at(0) || !L.at(1)) return false;
        size_t p = R.n - 1;
        long long g1 = units(p);
        if (!p || !R.a[p - 1]) return false;
        p--;
        long long g2 = units(p);
        if (g1 & 1 || g2 & 1) return false;
        size_t above = R.n - p;  // cells of the two runs
        if (split && !(list_split(p) && m >= 1 && (top.size() ? top[0] >= 10 : g2 >= 2))) join();
        if (!split && !list_whole(R.n - above, g2)) return false;
        size_t len = R.n - above;
        long long n = top.size();
        steps += 13 + 6 * g1 + 12 * g2 - 2 * n + 4 * (long long)(len - n);
        R.n = len;
        R.room(3 * (g1 + g2) + 8);
        for (long long g : {g2 + 1, g1 + 1}) {
            for (long long k = 0; k < g; k++) { R.a[R.n++] = 1; R.a[R.n++] = 0; R.a[R.n++] = 0; }
            R.a[R.n++] = 0;
            top.push_back(R.n);
        }
        low = R.n;
        m--;
        L.pop();
        L.pop();
        b = L.pop();
        q = C_;
        rounds++;
        return true;
    }

    // Plain moves: up to the next turn, or one cell near the ends of the tape.  False: the machine halts.
    bool run() {
        if (NEXT[q][b] < 0) return false;
        bool right = RIGHT[q][b];
        Side &from = right ? R : L, &to = right ? L : R;
        if (from.n >= 16 && to.n) {
            from.push(b);
            int k;
            do {
                to.room(16);
                __m128i c = _mm_loadu_si128((const __m128i *)&from.a[from.n - 16]);
                unsigned w = _mm_movemask_epi8(_mm_slli_epi16(c, 7));
                const Pass e = PASS[to.a[to.n - 1]][q][w];
                const uint64_t ones = 0x0101010101010101ull;
                _mm_storeu_si128((__m128i *)&to.a[to.n], _mm_set_epi64x(_pdep_u64(e.out >> 8, ones), _pdep_u64(e.out & 255, ones)));
                k = e.len;
                to.n += k;
                from.n -= k;
                q = e.state;
                steps += k;
                looks++;
                if (k < 16 || from.n < 17) break;
                b = from.a[from.n - 1];
            } while (NEXT[q][b] >= 0 && RIGHT[q][b] == right &&
                     !(q == D_ && !b && from.a[from.n - 2] && to.a[to.n - 1] && to.a[to.n - 2]));
            b = from.pop();
        } else {
            if (right && split && !R.n) join();
            int w = WR[q][b];
            if (w || to.n || (split && !right)) to.push(w);
            q = NEXT[q][b];
            b = from.pop();
            steps++;
        }
        if (right) low = std::min(low, R.n);
        return true;
    }
};

// The machine cell by cell, for `check`.
struct Plain {
    vector<uint8_t> t = vector<uint8_t>(1 << 22);
    size_t p = 1 << 21, lo = p, hi = p;
    int q;
    long long s = 0;
    explicit Plain(int start) : q(start) {}
    bool same(const Sim &x) {
        for (; s < (long long)x.steps; s++) {
            int a = t[p];
            t[p] = WR[q][a];
            p = RIGHT[q][a] ? p + 1 : p - 1;
            q = NEXT[q][a];
            lo = std::min(lo, p);
            hi = std::max(hi, p);
            if (q < 0 || p < 2 || p + 2 > t.size()) return false;
        }
        vector<uint8_t> r;  // right side of x, nearest cell first
        for (size_t i = 0; i < x.R.n; i++) r.push_back(x.R.at(i));
        if (x.split) {
            r.push_back(0);
            r.push_back(1);
            for (long long i = 0; i < x.m; i++) { r.push_back(0); r.push_back(0); r.push_back(1); }
        }
        if (q != x.q || t[p] != x.b) return false;
        for (size_t i = 0; i < std::max(x.L.n, p - lo); i++) if (x.L.at(i) != (i < p - lo ? t[p - 1 - i] : 0)) return false;
        for (size_t i = 0; i < std::max(r.size(), hi - p); i++) if ((i < r.size() ? r[i] : 0) != (i < hi - p ? t[p + 1 + i] : 0)) return false;
        return true;
    }
};

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: round_sim START(A..F) ROUNDS [check]\n"); return 2; }
    make_table();
    int start = argv[1][0] - 'A';
    long long rounds = atoll(argv[2]), next = 1;
    bool check = argc > 3;
    Sim x(start);
    Plain y(start);
    while (x.rounds < rounds) {
        if (x.jump()) {
            if (check && !y.same(x)) { printf("DIFFERENT at step %s, round %lld\n", dec(x.steps).c_str(), x.rounds); return 1; }
            if (x.rounds >= next || x.rounds == rounds) {
                printf("rounds %lld  steps %s  cells %lld  counter %lld  table look-ups %lld  whole readings %lld\n", x.rounds,
                       dec(x.steps).c_str(), (long long)(x.L.n + x.R.n) + 3 * x.m + 3, x.m, x.looks, x.whole);
                fflush(stdout);
                next = std::max(x.rounds + 1, x.rounds * 5 / 4);
            }
        } else if (!x.run()) {
            printf("HALT at step %s, after %lld rounds\n", dec(x.steps + 1).c_str(), x.rounds);
            return 0;
        }
    }
    if (check) printf("whole tape equal to the plain run after each of %lld jumps\n", x.rounds);
    return 0;
}
