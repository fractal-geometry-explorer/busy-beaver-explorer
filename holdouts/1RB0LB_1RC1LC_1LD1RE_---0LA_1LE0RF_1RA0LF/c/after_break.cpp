// What happens after the block at the left end has been broken, if the letters behind it are random?
//   g++ -O2 -o after_break c/after_break.cpp && ./after_break L 13 100 1000000
//   arguments: L or R (1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF or ..._1RE0RF_1RA0LF), words of the block, random letters, trials
// The map on two lists (lean/ListMachine.lean) starts with a trip to the left that comes to the block 1,2,1,(2,2,1)^n in state A, and runs until the
// block 1,2,1,2 is back, the machine halts, or (R only) a trip reaches the right end in state E and goes on for ever.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
enum { A, B, C, E, F4, F5, F6 };       // trips to the right
enum { lA, lB, lD, lD3 };              // trips to the left
static std::vector<int> runs;          // last = nearest
static std::vector<char> letters;      // 01 = 0, 10 = 1; last = nearest
static uint64_t seed = 88172645463325252ull;
static uint64_t rnd() { return seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17; }
static void put(int b) { letters.push_back(b); }
static void bs(int j) { while (j-- > 0) put(1); }
static void run(int k) { runs.push_back(k); }
static bool block() { return runs[0] == 1 && runs[1] == 2 && runs[2] == 1 && runs[3] == 2; }

int main(int argc, char **argv) {
    if (argc < 5) return puts("usage: after_break L|R WORDS LETTERS TRIALS"), 1;
    bool L = argv[1][0] == 'L';
    int words = atoi(argv[2]), len = atoi(argv[3]);
    long trials = atol(argv[4]), back = 0, halts = 0, forever = 0, right = 0, open = 0;
    seed ^= words * 7919;
    for (long t = 0; t < trials; t++) {
        runs = {1, 2, 1};
        for (int i = 0; i < words; i++) run(2), run(2), run(1);
        letters.clear();
        for (int i = 0; i < len; i++) put(rnd() >> 20 & 1);
        int s = lA, m = 0;
        bool left = true, broken = false, atRight = false, done = false;
        for (long step = 0; step < 400000 && !done; step++) {
            if (runs.size() > 3) {
                if (!block()) broken = true;
                else if (broken) { back++, done = true; break; }
            }
            if (left && runs.empty()) {
                left = false;
                if (s == lA) s = F5, m = 0;
                else if (s == lB) run(1), s = A, m = 3;
                else halts++, done = true;
            } else if (left) {
                int k = runs.back();
                runs.pop_back();
                if (s == lA) { bs((k - 1) / 2); if (k % 2) put(0); else s = lD; }
                else if (s == lB && k == 1) bs(2), s = lD;
                else if (s == lB) { bs((k - 2) / 2 + 3); if (k % 2) s = lD; else put(0), s = lA; }
                else if (k == 1 && s == lD) s = lB;
                else if (k == 2) { if (s == lD) put(0), put(0), put(1); else put(0), put(1), put(0), put(1); s = lA; }
                else if (k == 3) { put(0); if (s == lD3) put(1); s = lD3; }
                else if (k == 1) { if (runs.empty()) run(3); else runs.back() += 3; if (L) run(2); m = 0, s = B, left = false; }
                else run(k - 3), run(2), m = 0, s = s == lD ? E : F6, left = false;
            } else if (letters.empty()) {
                atRight |= broken;
                switch (s) {
                case A: case F5: run(m + 1), run(2), m = 2; break;
                case B: if (L) m += 2; else run(m + 2), m = 2; break;
                case C: m += 2; break;
                case E: if (L) m += 5; else forever++, done = true; break;
                case F4: run(m + 1), m = 2; break;
                case F6: m += 4; break;
                }
                run(m), put(0), put(1), s = lA, left = true;
            } else {
                int b = letters.back();
                letters.pop_back();
                switch (2 * s + b) {
                case 2 * A: s = F6; break;
                case 2 * A + 1: s = F4; break;
                case 2 * B: case 2 * B + 1: if (!L) run(m + 2), m = 0; s = b ? A : E; break;
                case 2 * C: if (L) run(m + 2), m = 0; s = B; break;
                case 2 * C + 1: if (L) m += 3, s = B; else m += 1, s = E; break;
                case 2 * E: m += 3, s = F5; break;
                case 2 * E + 1: m += 2, s = A; break;
                case 2 * F4: put(1), run(m + 1), s = lD, left = true; break;
                case 2 * F4 + 1: run(m + 1), run(2), m = 0, s = C; break;
                case 2 * F5: run(m + 1), m = 0, s = C; break;
                case 2 * F5 + 1: m += 2, s = C; break;
                case 2 * F6: run(m + 1), s = lB, left = true; break;
                case 2 * F6 + 1: run(m + 4), m = 0, s = C; break;
                }
            }
        }
        if (!done) open++;
        if (atRight) right++;
    }
    printf("%s, %d words, %d letters, %ld trials: at the right end while broken %ld, halts %ld, runs right for ever %ld, block back %ld, undecided %ld\n",
           argv[1], words, len, trials, right, halts, forever, back, open);
}
