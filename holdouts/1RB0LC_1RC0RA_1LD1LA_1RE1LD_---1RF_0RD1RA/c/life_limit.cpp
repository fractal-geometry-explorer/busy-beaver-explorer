// The limit on the ticks of a word, N(w) + 2 <= B(F) = 3 * 2^((F-1)/4), and the steps of its proof, on words.
//
//   g++ -O2 -std=c++17 life_limit.cpp -o life_limit && ulimit -s unlimited
//   ./life_limit steps SEED SECONDS MAXBLOCK   random words: the limit and every step of the argument
//   ./life_limit breaks CELLS                  all words [P, p, 1] with P of up to CELLS cells whose clock p breaks in this
//                                              trip: how they go on, and the largest (N+3)/B when no clock breaks later
//
// F = cells of the full row on which w ends. B(F) doubles when four cells are stripped from the right.
#define main round_map_main
#include "round_map.cpp"
#undef main

int cells(const Word &w) { return accumulate(w.begin(), w.end(), (int)w.size() - 1); }
double B_of(int f) { return 3 * pow(2, (f - 1) / 4.0) * (1 + 1e-12); }

bool run(Word w, long &n, int &f, long most = 60000) {
    n = 0;
    for (long i = 0; i < most; i++) {
        Exit e = trip(A, w);
        if (e.first >= D) {
            f = cells(w);
            return true;
        }
        w = e.second, n += e.first == B;
    }
    return false;
}

// The block p of a clock [P, p, 1] with p = 1 or 2 mod 4: the only shape in which P runs down.
int clock_block(const Word &w) {
    int y = w.size();
    return y > 1 && w[y - 1] == 1 && w[y - 2] >= 5 && (w[y - 2] % 4 == 1 || w[y - 2] % 4 == 2) ? w[y - 2] : 0;
}
bool same_clock(const Word &w, int p) {
    int z = w.size();
    return z > 1 && ((w[z - 1] == 1 && w[z - 2] == p) || (p % 4 == 2 && w[z - 1] == 2 && w[z - 2] == p - 1));
}
int clock_bits(int p) { return p % 4 == 1 ? p / 4 - 1 : p / 4; }

// Four cells at the right end that only count: 1111 (N = 2N') and 0101 (N = 2N' + 1).
int strip(Word &w) {
    int y = w.size();
    if (w[y - 1] > 4) return w[y - 1] -= 4, 0;
    if (y > 2 && w[y - 1] == 1 && w[y - 2] == 1) return w.resize(y - 2), 1;
    return -1;
}

int steps(int seed, double seconds, int max_block) {
    enum { LIMIT, LIMIT_ONE, TWO_ONE, STRIP, TICKS, ENDING, CELLS, GAP, DROP, FULL, GROWS, KINDS };
    const char *name[] = {"N + 2 <= B",         "N + 3 <= B for a last block 1", "[P, 2, 1] lasts as long as P",
                          "strips of 4 cells",  "ticks before a clock breaks",   "last block after a trip",
                          "cells after a break", "F - F(P) - p >= 5",            "that gap drops by 2 or more",
                          "N + 3 <= 0.51 B if F = cells",  "N + 3 <= 0.71 B if F = cells + 1"};
    long tested[KINDS] = {}, failed[KINDS] = {};
    auto check = [&](int kind, bool ok, const Word &w) {
        tested[kind]++;
        if (!ok && !failed[kind]++) printf("FAILS: %s at %s\n", name[kind], show(w).c_str());
    };
    mt19937 rng(seed);
    max_asks = LONG_MAX, work_limit = LONG_MAX;
    clock_t start = clock();
    while (clock() - start < seconds * CLOCKS_PER_SEC) {
        Word w;
        for (int k = 1 + rng() % 6; k > 0; k--) w.push_back(1 + rng() % (rng() % 3 ? 4 : max_block));
        if (rng() % 2) w.push_back(5 + rng() % 14), w.push_back(1);
        long n;
        int f, last_gap = -1;
        if (!run(w, n, f)) continue;
        while (true) {
            check(LIMIT, n + 2 <= B_of(f), w);
            if (w.back() == 1) check(LIMIT_ONE, n + 3 <= B_of(f), w);
            if (f >= 13 && f == cells(w)) check(FULL, n + 3 <= 0.51 * B_of(f), w);
            if (f >= 13 && f == cells(w) + 1) check(GROWS, n + 3 <= 0.71 * B_of(f), w);
            int y = w.size();
            if (y > 2 && w[y - 1] == 1 && w[y - 2] == 2) {
                long n2;
                int f2;
                if (run(Word(w.begin(), w.end() - 2), n2, f2)) check(TWO_ONE, n2 == n && f2 + 5 == f, w);
                break;
            }
            Word before = w;
            int digit = strip(w);
            if (digit >= 0) {
                check(STRIP, n % 2 == digit, before);
                n /= 2, f -= 4;
                continue;
            }
            int p = clock_block(w);
            Exit e = trip(A, w);
            if (e.first >= D) break;
            if (!p) {
                int last = e.second.back();
                if (cells(w) > 3) check(ENDING, e.first == B ? last == 1 || last > 4 : last == 2 || last > 4, w);
                w = e.second, n -= e.first == B;
                continue;
            }
            long left, ticks = 0;
            int f_left;
            if (!run(Word(w.begin(), w.end() - 2), left, f_left)) break;
            bool ended = false;
            while (same_clock(w, p)) {
                e = trip(A, w);
                if (e.first >= D) {
                    ended = true;
                    break;
                }
                w = e.second, ticks += e.first == B;
            }
            if (ended) break;
            int gap = f - f_left - p;
            check(TICKS, ticks <= (left >> clock_bits(p)) + 1, before);
            check(CELLS, cells(w) >= f_left + p + 5, before);
            check(GAP, gap >= 5, before);
            if (last_gap >= 0) check(DROP, gap <= last_gap - 2, before);
            last_gap = gap, n -= ticks;
        }
        trim_memo();
    }
    bool ok = true;
    for (int i = 0; i < KINDS; i++) printf("%-32s %8ld tested, %ld fail\n", name[i], tested[i], failed[i]), ok &= !failed[i];
    return !ok;
}

int breaks(int max_cells) {
    max_asks = LONG_MAX, work_limit = LONG_MAX;
    long later = 0, two = 0, rows = 0;
    map<bool, pair<double, Word>> most;  // does the full row of P have a block 2? -> largest share, first word
    for (int len = 1; len <= max_cells; len++) {
        for (long bits = 1; bits < 1L << len; bits += 2) {
            if (!(bits >> (len - 1) & 1)) continue;
            Word left(1, 0);
            bool two_zeros = false;
            for (int i = len - 1; i >= 0; i--) {
                if (bits >> i & 1) left.back()++;
                else if (left.back()) left.push_back(0);
                else two_zeros = true;
            }
            if (two_zeros) continue;
            Word row = left;
            long n = 0;
            for (Exit e; (e = trip(A, row)).first < D; row = e.second) n += e.first == B;
            for (int p : {6, 9, 10, 13, 14, 17, 18}) {
                if (n >> clock_bits(p)) continue;
                Word w = left;
                w.push_back(p), w.push_back(1);
                Word first = w;
                Exit e = trip(A, w);
                if (e.first >= D) continue;
                w = e.second;
                double share = 3;  // N + 3, in units of the stripped word
                int stripped = 0;
                while (true) {
                    int y = w.size(), digit = strip(w);
                    if (digit >= 0) {
                        share = (share + digit) / 2, stripped += 4;
                    } else if (y > 1 && w[y - 1] == 1 && w[y - 2] == 2) {
                        two++;
                        break;
                    } else if (clock_block(w)) {
                        later++;
                        break;
                    } else {
                        e = trip(A, w);
                        if (e.first >= D) {
                            rows++;
                            share /= B_of(cells(w));
                            bool has_two = false;
                            for (size_t i = 1; i < row.size(); i += 2) has_two |= row[i] == 2;
                            auto &m = most[has_two];
                            if (cells(w) + stripped >= 25 && share > m.first) m = {share, first};
                            break;
                        }
                        w = e.second, share += e.first == B;
                    }
                }
            }
            trim_memo();
        }
    }
    printf("after the break: %ld break another clock, %ld reach [P, 2, 1], %ld reach a full row\n", later, two, rows);
    for (auto &[has_two, m] : most)
        printf("full row, F >= 25, row of P %s a block 2: largest (N+3)/B = %.4f, from %s\n", has_two ? "with" : "without",
               m.first, show(m.second).c_str());
    return 0;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "";
    if (mode == "steps" && argc == 5) return steps(atoi(argv[2]), atof(argv[3]), atoi(argv[4]));
    if (mode == "breaks" && argc == 3) return breaks(atoi(argv[2]));
    fprintf(stderr, "usage: see the top of life_limit.cpp\n");
    return 2;
}
