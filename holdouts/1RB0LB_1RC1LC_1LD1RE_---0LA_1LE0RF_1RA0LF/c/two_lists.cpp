// The machine on two lists (lean/ListMachine.lean: `next`), run from blank tape.
//   g++ -O2 -o two_lists c/two_lists.cpp && ./two_lists L 60      1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF, 60 seconds
//   ./two_lists R 60                                              1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF
//   ./two_lists L 0 20000000                                      stop after so many rules; prints both lists
// Left list: lengths of the runs of 1s, top = nearest. Right list: letters 01 (0) and 10 (1), top = nearest.
// Counts how often each length of a stretch of alternating letters comes up (the repeats 1001 1001 ...), and the arrivals at the ends.
// Step counts are those of the Lean rules; where a trip turns, the rule read next is counted from one step in.
#include <cstdio>
#include <cstdlib>
#include <ctime>
typedef unsigned long long u64;
static const int N = 1 << 26;
static unsigned char R[N];
static int alt[N], Lr[N];
static int nr, nl;
static u64 stretches[4096], rightEnd[7], leftEnd[4], d3one;
enum { A, B, C, E, F4, F5, F6 };       // trips to the right
enum { lA, lB, lD, lD3 };              // trips to the left
static inline void put(int b) {
    R[nr] = b;
    int a = nr && R[nr - 1] != b ? alt[nr - 1] + 1 : 1;
    stretches[a < 4095 ? a : 4095]++;
    alt[nr++] = a;
}
static inline void run(int k) { Lr[nl++] = k; }
static void bs(int j) { while (j-- > 0) put(1); }
// The class of the left list (lean/Safe.lean): true if it is z, that is, from the far end an odd number of runs of one 1, then a longer run.
static u64 classZ;
static bool isZ() { int i = 0; while (i < nl && Lr[i] == 1) i++; return i % 2 && i < nl; }
// The block (lean/Block.lean): the list begins at the far end with the runs 1, 2, 1, 2.
static u64 blockless, blocklessLast;
static bool block() { return nl > 3 && Lr[0] == 1 && Lr[1] == 2 && Lr[2] == 1 && Lr[3] == 2; }

int main(int argc, char **argv) {
    if (argc < 3) return puts("usage: two_lists L|R SECONDS [RULES]"), 1;
    bool L = argv[1][0] == 'L';
    int secs = atoi(argv[2]);
    u64 limit = argc > 3 ? strtoull(argv[3], 0, 10) : ~0ull, rules = 0, steps = L ? 80 : 74;
    time_t t0 = time(0);
    const char *end = "stopped";
    run(1), run(2), run(2), put(0), put(1);
    int s = lA, m = 0;
    bool left = true;
    static const int right[2][7][2] = {{{4, 28}, {2, 4}, {14, 6}, {8, 2}, {0, 4}, {18, 4}, {0, 4}},
                                       {{4, 28}, {2, 4}, {14, 2}, {2, 2}, {0, 4}, {18, 4}, {0, 4}}};
    bool wasBlock = true;
    while (rules < limit) {
        if (nl > 3 && block() != wasBlock) {
            wasBlock = !wasBlock;
            // letters that do not continue the pattern of period 4 which the old block leaves behind
            int k = nr - 1;
            while (k > 4 && R[k] == R[k - 4]) k--;
            if (!wasBlock && steps > 20000) printf("block broken at step %llu: %d letters on the right, %d of them behind the image of the old block\n", steps, nr, k - 3);
        }
        if ((++rules & 0xffffff) == 0 && limit == ~0ull && time(0) - t0 > secs) break;
        if (nr > N - 1000000 || nl > N - 1000) { end = "list full"; break; }
        if (left) {
            if (!nl) {
                leftEnd[s]++;
                if (s == lA) s = F5, m = 0, steps += L ? 11 : 5;
                else if (s == lB) run(1), s = A, m = 3, steps += L ? 42 : 30;
                else { end = "HALT"; break; }
                left = false;
                continue;
            }
            int k = Lr[--nl];
            if (s == lA) {
                int j = (k - 1) / 2;
                bs(j), steps += 18 * j + 3 + k % 2;
                if (k % 2) put(0); else s = lD;
            } else if (s == lB && k == 1) bs(2), s = lD, steps += 2;
            else if (s == lB) {
                int j = (k - 2) / 2;
                bs(j + 3), steps += 18 * j + 21 - k % 2;
                if (k % 2) s = lD; else put(0), s = lA;
            } else if (k == 1 && s == lD) s = lB, steps += 38;
            else if (k == 2) {
                if (s == lD) put(0), put(0), put(1); else put(0), put(1), put(0), put(1);
                s = lA, steps += 5;
            } else if (k == 3) {
                put(0);
                if (s == lD3) put(1);
                s = lD3, steps += 4;
            } else if (k == 1) {  // D3 at a run of 1: three 1s join the next run
                d3one++;
                if (nl) Lr[nl - 1] += 3; else run(3);
                if (L) run(2);
                m = 0, s = B, left = false, steps += 28;
            } else run(k - 3), run(2), m = 0, steps += s == lD ? 30 : 36, s = s == lD ? E : F6, left = false;
        } else if (!nr) {
            rightEnd[s]++, classZ += isZ();
            if (!block()) blockless++, blocklessLast = steps;
            switch (s) {
            case A: run(m + 1), run(2), m = 2, steps += 60; break;
            case B: if (L) m += 2; else run(m + 2), m = 2; steps += 25; break;
            case C: m += 2, steps += 24; break;
            case E:
                if (!L) { end = "E at the right end: runs to the right for ever"; goto done; }
                m += 5, steps += 30; break;
            case F4: run(m + 1), m = 2, steps += 13; break;
            case F5: run(m + 1), run(2), m = 2, steps += 61; break;
            case F6: m += 4, steps += 13; break;
            }
            run(m), put(0), put(1), s = lA, left = true;
        } else {
            int b = R[--nr];
            steps += right[!L][s][b];
            switch (2 * s + b) {
            case 2 * A: s = F6; break;
            case 2 * A + 1: s = F4; break;
            case 2 * B: case 2 * B + 1: if (!L) run(m + 2), m = 0; s = b ? A : E; break;
            case 2 * C: if (L) run(m + 2), m = 0; s = B; break;
            case 2 * C + 1: if (L) m += 3, s = B; else m += 1, s = E; break;
            case 2 * E: m += 3, s = F5; break;
            case 2 * E + 1: m += 2, s = A; break;
            case 2 * F4: put(1), run(m + 1), s = lD, left = true, steps += 12; break;
            case 2 * F4 + 1: run(m + 1), run(2), m = 0, s = C; break;
            case 2 * F5: run(m + 1), m = 0, s = C; break;
            case 2 * F5 + 1: m += 2, s = C; break;
            case 2 * F6: run(m + 1), s = lB, left = true, steps += 28; break;
            case 2 * F6 + 1: run(m + 4), m = 0, s = C; break;
            }
        }
    }
done:
    printf("%s after %llu rules, %llu steps; %d runs, %d letters\n", end, rules, steps, nl, nr);
    printf("arrivals at the left end in A, B, D, D3: %llu %llu %llu %llu\n", leftEnd[0], leftEnd[1], leftEnd[2], leftEnd[3]);
    printf("arrivals at the right end in A, B, C, E, F4, F5, F6:");
    for (u64 x : rightEnd) printf(" %llu", x);
    printf("\nof these with a left list of class z: %llu; without the block: %llu, the last at step %llu", classZ, blockless, blocklessLast);
    printf("\nD3 at a run of 1: %llu\nstretches of alternating letters, length: how often written\n", d3one);
    for (int i = 1; i < 4096; i++) if (stretches[i]) printf("%d: %llu\n", i, stretches[i]);
    if (limit != ~0ull) {
        printf("%s state %d, m = %d\n", left ? "left" : "right", s, m);
        for (int i = nl; i--;) printf("%d ", Lr[i]);
        puts("");
        for (int i = nr; i--;) putchar("ab"[R[i]]);
        puts("");
    }
}
