// A run of a two-symbol Turing machine that logs its visits to the two ends of the visited tape.
//
// A visit to an end: the head comes within NEAR cells of it after having been more than FAR cells away. Logged per visit: step, state,
// depth of the trip before it (largest distance from the end since the last visit), where the end is, and a hash of the first
// 16, 32, ..., 32768 cells of the tape counted from the end (at the right end read right to left).
//
// Away from the ends the tape is run 8 cells at a time from a table (exact: steps and depths are the same as cell by cell).
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
typedef uint8_t u8;
typedef uint64_t u64;
typedef int64_t i64;

constexpr int NEAR = 6, FAR = 14, NWIN = 12, SMALL = 8;   // windows 16 << w; the first SMALL are hashed at every visit
constexpr i64 CELLS = i64(1) << 31;                       // tape, one bit a cell, allocated lazily
constexpr int HEAD = 1 << 16, TAIL = 1 << 17;             // visits kept: the first HEAD and the last TAIL

struct Visit {
    i64 step;
    i64 end;       // how far the end has moved out from the start cell
    i64 depth;
    int state;
    u64 h[NWIN];   // 0: not computed
};

struct Log {
    i64 n = 0;
    std::vector<Visit> head, ring;
    void add(const Visit &v) {
        if ((i64)head.size() < HEAD) head.push_back(v);
        if ((i64)ring.size() < TAIL) ring.push_back(v);
        else ring[n % TAIL] = v;
        n++;
    }
    std::vector<Visit> tail() const {   // the last visits, oldest first
        if (n <= TAIL) return ring;
        std::vector<Visit> r(ring.begin() + n % TAIL, ring.end());
        r.insert(r.end(), ring.begin(), ring.begin() + n % TAIL);
        return r;
    }
};

enum Why { STEPS, HALT, LOOP, EDGE };
inline const char *why_name(int w) { static const char *n[] = {"steps", "halt", "loop", "edge"}; return n[w]; }

inline u64 bitrev(u64 x) {
    x = __builtin_bswap64(x);
    x = (x >> 4 & 0x0f0f0f0f0f0f0f0fULL) | (x & 0x0f0f0f0f0f0f0f0fULL) << 4;
    x = (x >> 2 & 0x3333333333333333ULL) | (x & 0x3333333333333333ULL) << 2;
    return (x >> 1 & 0x5555555555555555ULL) | (x & 0x5555555555555555ULL) << 1;
}

struct Machine {
    int nx[12], wr[12], mv[12];   // index 2 * state + symbol; nx < 0: halt
    // 8-cell blocks: B[2048 * position + 256 * state + byte]
    struct Block { u8 byte, state, right, lo, hi, kind; uint16_t steps; };   // kind 0 leaves the block, 1 halts, 2 never leaves
    std::vector<Block> B;
    explicit Machine(const char *m) {
        for (int i = 0; i < 12; i++) {
            const char *p = m + i / 2 * 7 + i % 2 * 3;
            if (p[0] == '-') { nx[i] = -1; continue; }
            wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1; nx[i] = p[2] - 'A';
        }
        B.resize(8 * 2048);
        for (int pos = 0; pos < 8; pos++) for (int s = 0; s < 6; s++) for (int b = 0; b < 256; b++) {
            int h = pos, q = s, t = b, k = 0, lo = pos, hi = pos, kind = 0;
            while (h >= 0 && h < 8) {
                int i = 2 * q + (t >> h & 1);
                if (nx[i] < 0) { kind = 1; break; }
                if (k > 6 * 8 * 256) { kind = 2; break; }
                t = (t & ~(1 << h)) | wr[i] << h;
                h += mv[i]; q = nx[i]; k++;
                if (h >= 0 && h < lo) lo = h;
                if (h < 8 && h > hi) hi = h;
            }
            B[2048 * pos + 256 * s + b] = {(u8)t, (u8)q, (u8)(h == 8), (u8)lo, (u8)hi, (u8)kind, (uint16_t)k};
        }
    }
};

struct Run {
    const Machine &M;
    u8 *t;
    i64 h = CELLS / 2, lo, hi, k = 0, mx, mn;   // mx, mn: furthest cells since the last time near the left, right end
    int s = 0, why = STEPS;
    bool stL = false, stR = false;
    Log log[2];

    explicit Run(const Machine &m, int state = 0, const std::string &tape = "", i64 head = 0) : M(m), s(state) {
        t = (u8 *)calloc(CELLS / 8, 1);
        if (!t) { perror("tape"); exit(2); }
        i64 o = h;
        for (size_t i = 0; i < tape.size(); i++) if (tape[i] == '1') set(o + i, 1);
        lo = o; hi = o + (tape.empty() ? 0 : (i64)tape.size() - 1);
        h = o + head; mx = mn = h;
    }
    Run(const Run &) = delete;
    ~Run() { free(t); }
    int get(i64 p) const { return t[p >> 3] >> (p & 7) & 1; }
    void set(i64 p, int b) { t[p >> 3] = (t[p >> 3] & ~(1 << (p & 7))) | b << (p & 7); }
    u64 bits(i64 p) const {   // cells p .. p+63, cell p lowest
        u64 a; memcpy(&a, t + (p >> 3), 8);
        int r = p & 7;
        return r ? a >> r | (u64)t[(p >> 3) + 8] << (64 - r) : a;
    }
    std::string tape() const { std::string r; for (i64 p = lo; p <= hi; p++) r += '0' + get(p); return r; }

    void visit(int e, i64 depth) {
        Visit v; v.step = k; v.depth = depth; v.state = s; v.end = e ? hi - CELLS / 2 : CELLS / 2 - lo;
        // the long windows only where visits are rare, so that hashing stays a small part of the time
        int nw = (log[e].n + 1) * 20000 < k ? NWIN : SMALL;
        u64 x = 0x9e3779b97f4a7c15ULL; i64 j = 0;
        for (int w = 0; w < NWIN; w++) {
            if (w >= nw) { v.h[w] = 0; continue; }
            auto word = [&](i64 at) { return e ? bitrev(bits(hi - at - 63)) : bits(lo + at); };
            i64 L = 16 << w;
            if (L < 64) { v.h[w] = mix(x ^ (word(0) & ((u64(1) << L) - 1))) | 1; continue; }
            for (; j < L; j += 64) x = mix(x ^ word(j));
            v.h[w] = x | 1;
        }
        log[e].add(v);
    }
    static u64 mix(u64 x) { x *= 0xff51afd7ed558ccdULL; x ^= x >> 32; x *= 0xc4ceb9fe1a85ec53ULL; return x ^ x >> 29; }

    bool cell() {   // one step near an end; false: stop
        int i = 2 * s + get(h);
        if (M.nx[i] < 0) { why = HALT; return false; }
        set(h, M.wr[i]); h += M.mv[i]; s = M.nx[i]; k++;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h < 1 << 17 || h > CELLS - (1 << 17)) { why = EDGE; return false; }
        if (h > mx) mx = h;
        if (h < mn) mn = h;
        i64 dl = h - lo, dr = hi - h;
        if (dl < NEAR) { if (stL) visit(0, mx - lo); stL = false; mx = h; }
        else if (dl > FAR) stL = true;
        if (dr < NEAR) { if (stR) visit(1, hi - mn); stR = false; mn = h; }
        else if (dr > FAR) stR = true;
        return true;
    }

    void run(i64 S, bool blocks = true) {
        while (k < S) {
            i64 a = (lo >> 3) + 4, b = (hi >> 3) - 4, c = h >> 3;
            if (!blocks || c <= a || c >= b) { if (!cell()) return; continue; }
            stL = stR = true;
            int pos = h & 7, q = s; i64 kk = k, x = mx, n = mn;
            const Machine::Block *T = M.B.data();
            while (c > a && c < b && kk < S) {
                const auto &r = T[2048 * pos + 256 * q + t[c]];
                if (r.kind) { h = c * 8 + pos; s = q; k = kk; mx = x; mn = n; why = r.kind == 1 ? HALT : LOOP; return finish_block(); }
                t[c] = r.byte;
                i64 u = c * 8 + r.hi, v = c * 8 + r.lo;
                if (u > x) x = u;
                if (v < n) n = v;
                kk += r.steps; q = r.state;
                c += r.right ? 1 : -1; pos = r.right ? 0 : 7;
            }
            h = c * 8 + pos; s = q; k = kk; mx = std::max(x, h); mn = std::min(n, h);
        }
        why = STEPS;
    }
    void finish_block() { if (why == HALT) while (cell()) {} }   // walk to the halt itself
};
