// The rebuild map of 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA--- (lean/Rebuild.lean, `next`) on a queue of bits.
//
//   g++ -O3 -march=native -o rebuild_queue rebuild_queue.cpp
//   ./rebuild_queue REBUILDS [list]     from (L, Z) = (6, 61); `list` prints L after every rebuild
//
// The map reads the base-4 digits of Z, lowest first, up to the first digit 2 or 3.  With j digits before it,
// L' = L + 3 + 5j and Z' = 2^L' + (Z >> (2j + 1)) - v, where v has at most 5j + 3 bits.  So Z is a queue: 2j + 1 bits
// leave at the low end, a new 1 enters 7j + 4 places above the last one, and only the lowest bits change otherwise.
// A rebuild costs O(j), whatever the size of Z.  Stops if Z has only the digits 0 and 1.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef uint64_t u64;
static std::vector<u64> A(1 << 14, 0), V;                       // the bits of Z from position p on; the number v
static u64 next_one(u64 b) {
    u64 w = b >> 6, x = A[w] & (~0ull << (b & 63));
    while (!x) { if (++w >= A.size()) return ~0ull; x = A[w]; }
    return w * 64 + __builtin_ctzll(x);
}
static void add_ones(u64 e) {                                    // v += 2^e - 1
    size_t i = e >> 6; if (V.size() < i + 2) V.resize(i + 2, 0);
    for (u64 q = 1ull << (e & 63); ; q = 1, i++) { if (i >= V.size()) V.push_back(0); V[i] += q; if (V[i] >= q) break; }
    for (i = 0; V[i]-- == 0; i++) {}
}
static void push_one(u64 a) {                                    // v = (2v + 1) 2^a
    u64 w = (a + 1) >> 6, b = (a + 1) & 63; size_t n = V.size(); V.resize(n + w + 1, 0);
    for (size_t i = n + w + 1; i-- > 0;) {
        u64 x = i >= w && i - w < n ? V[i - w] << b : 0;
        if (b && i >= w + 1 && i - w - 1 < n) x |= V[i - w - 1] >> (64 - b);
        V[i] = x;
    }
    V[a >> 6] |= 1ull << (a & 63);
    while (V.size() > 1 && !V.back()) V.pop_back();
}
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: rebuild_queue REBUILDS [list]\n"); return 1; }
    long long K = atoll(argv[1]), next_print = 10; bool list = argc > 2 && !strcmp(argv[2], "list");
    u64 p = 0, L = 6, sum = 0, odd = 0, longest = 0, even_row = 0, even_max = 0; A[0] = 61;
    static u64 hist[65536];
    for (long long k = 1; k <= K; k++) {
        u64 q = p, L2 = L + 1, j = 0; V.assign(1, 0);
        for (;;) {
            u64 n = next_one(q + 1);
            if (n == ~0ull) { printf("rebuild %lld: only the digits 0 and 1, L = %lu\n", k, L); return 0; }
            u64 gap = n - q - 1, m = gap / 2; add_ones(gap + 1); q = n;
            if (gap & 1) { push_one(5 * m + 4); L2 += 5 * m + 5; j += m + 1; }
            else { push_one(5 * m + 1); L2 += 5 * m + 2; j += m; break; }
        }
        if (L2 != L + 3 + 5 * j || q - p != 2 * j + 1) { printf("the formula for L is wrong\n"); return 1; }
        p = q; L = L2; u64 w = p >> 6, b = p & 63, t = p + L, borrow = 0;
        if ((t >> 6) + 8 >= A.size()) A.resize(2 * A.size(), 0);
        A[w] &= ~0ull << b;
        for (size_t i = 0; (i <= V.size() || borrow) && w + i < A.size(); i++) {
            u64 x = i < V.size() ? V[i] << b : 0; if (b && i > 0 && i <= V.size()) x |= V[i - 1] >> (64 - b);
            u64 a = A[w + i], d = a - x; u64 c = (a < x) | (d < borrow); A[w + i] = d - borrow; borrow = c;
        }
        for (u64 i = t >> 6, x = 1ull << (t & 63); i < A.size(); i++, x = 1) { A[i] += x; if (A[i] >= x) break; }
        sum += j; odd += j & 1; hist[j < 65535 ? j : 65535]++; if (j > longest) longest = j;
        even_row = j & 1 ? 0 : even_row + 1; if (even_row > even_max) even_max = even_row;
        if (list) printf("%lu\n", L);
        if (!list && (k == next_print || k == K)) {
            printf("rebuild %lld: L = %lu, digits read before the stop: mean %.4f, longest %lu, odd %.4f; longest row of even ones %lu\n",
                   k, L, (double)sum / k, longest, (double)odd / k, even_max);
            fflush(stdout); if (k == next_print) next_print *= 10;
        }
    }
    if (list) return 0;
    u64 ones = 0, last = next_one(p), odd_at = 0, odds = 0, gap, runs[64] = {0}, start = last, big = 0;       // the gaps in the queue
    for (u64 x; (x = next_one(last + 1)) != ~0ull; last = x) { ones++; gap = x - last; if (gap & 1) { odds++; odd_at = last; u64 r = last - start; if (r) runs[63 - __builtin_clzll(r)]++; if (r > big) big = r; start = x; } }
    printf("queue: %lu bits, %lu gaps, %lu of them odd, the last odd one %lu bits from the low end\n", last - p, ones, odds, odd_at - p);
    printf("stretches with even gaps only, by length: longest %lu bits;", big); for (int i = 0; i < 24; i++) printf(" 2^%d: %lu", i, runs[i]); printf("\n");
    printf("rebuilds with j = 0, 1, 2, ...:"); for (int i = 0; i < 24; i++) printf(" %lu", hist[i]); printf("\n");
}
