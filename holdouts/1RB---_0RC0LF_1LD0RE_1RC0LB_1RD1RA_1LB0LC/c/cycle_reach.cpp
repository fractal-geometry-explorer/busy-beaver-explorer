// Cycle starts of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, with whole rounds jumped (round_sim.cpp).
//
// A cycle start is: state B on the 0 of `0 1 (001)^N` with nothing after it, and on the left (nearest cell first)
// 1 1 1, blocks (011)^k 0111, and an end piece.  Its reach is d = (N - 1) / 2 - (number of blocks).
//
// usage: cycle_reach real START STEPS
//          runs from blank tape (START as in round_sim) and prints step, N, number of blocks and d at each cycle start
//        cycle_reach draw SEED SECONDS BLOCKS W|FILE [LAST SIZES]
//          runs cycle after cycle, each exact; before each one the list is brought to BLOCKS blocks by dropping or
//          adding some at the near end, and d is drawn: evenly from -W to W, or as stretches of 20 consecutive
//          values of FILE (one integer a line, 999 between runs).  With LAST: the sizes of the last LAST even blocks before the first odd one
//          (or before the end piece) are drawn again too, evenly from 0, 2, ..., 2 SIZES - 2.
//          Prints the first 5 cycles that halt, and the totals.
// build: g++ -O2 -march=native -o cycle_reach cycle_reach.cpp
#define main round_sim_main
#include "round_sim.cpp"
#undef main
#include <ctime>
#include <random>

// Is this a cycle start?  Returns its counter N, or 0.
static long long counter(const Sim &x) {
    if (x.q != B_ || x.b || x.split || !x.L.at(0) || !x.L.at(1) || !x.L.at(2) || !x.R.at(0)) return 0;
    size_t p = x.R.n - 1;
    const long long n = x.units(p);
    return p ? 0 : n;
}

// Reads the left side: sizes of the blocks, nearest first, and the end piece.
static void read_left(const Sim &x, vector<int> &blocks, string &end) {
    blocks.clear();
    end.clear();
    size_t i = 3;
    while (true) {
        size_t j = i;
        int k = 0;
        while (j + 3 < x.L.n && !x.L.at(j) && x.L.at(j + 1) && x.L.at(j + 2) && !x.L.at(j + 3)) j += 3, k++;
        if (j + 4 > x.L.n || x.L.at(j) || !x.L.at(j + 1) || !x.L.at(j + 2) || !x.L.at(j + 3)) break;
        blocks.push_back(k);
        i = j + 4;
    }
    for (; i < x.L.n; i++) end += char('0' + x.L.at(i));
}

static void write_start(Sim &x, const vector<int> &blocks, const string &end, long long n) {
    x.q = B_;
    x.b = 0;
    x.split = false;
    x.m = 0;
    x.top.clear();
    x.low = x.bad = 0;
    x.steps = 0;
    x.L.n = x.R.n = 0;
    for (size_t i = end.size(); i--;) x.L.push(end[i] - '0');
    for (size_t i = blocks.size(); i--;) {
        for (int c : {1, 1, 1, 0}) x.L.push(c);
        for (int k = 0; k < blocks[i]; k++) for (int c : {1, 1, 0}) x.L.push(c);
    }
    for (int c : {1, 1, 1}) x.L.push(c);
    for (long long i = 0; i < n; i++) for (int c : {1, 0, 0}) x.R.push(c);
    x.R.push(1);
}

// Runs to the next cycle start; false: the machine halts.
static bool cycle(Sim &x) {
    while (true) {
        if (x.jump()) continue;
        if (!x.run()) return false;
        if (counter(x)) return true;
    }
}

#ifndef CYCLE_REACH_PARTS_ONLY   // queue_run.cpp uses the functions above
int main(int argc, char **argv) {
    const string mode = argc > 1 ? argv[1] : "";
    make_table();
    vector<int> blocks;
    string end;
    if (mode == "real" && argc == 4) {
        Sim x(argv[2][0] - 'A');
        const double limit = atof(argv[3]);
        while ((double)x.steps < limit) {
            if (!cycle(x)) { printf("HALT at step %s\n", dec(x.steps + 1).c_str()); return 0; }
            read_left(x, blocks, end);
            const long long n = counter(x), nb = blocks.size();
            printf("%s N %lld blocks %lld d %lld\n", dec(x.steps).c_str(), n, nb, (n - 1) / 2 - nb);
        }
        return 0;
    }
    if (mode != "draw" || (argc != 6 && argc != 8)) { fprintf(stderr, "usage: see the head of cycle_reach.cpp\n"); return 2; }
    std::mt19937_64 rng(atoi(argv[2]));
    const double seconds = atof(argv[3]);
    const size_t keep = atoi(argv[4]);
    vector<int> values;
    if (FILE *f = fopen(argv[5], "r")) {
        for (int z; fscanf(f, "%d", &z) == 1;) values.push_back(z);
        fclose(f);
    }
    const int width = atoi(argv[5]), last = argc == 8 ? atoi(argv[6]) : 0, sizes = argc == 8 ? atoi(argv[7]) : 1;
    size_t at = 0;
    int left = 0;
    auto reach = [&]() -> int {
        if (values.empty()) return int(rng() % (2 * width + 1)) - width;
        while (!left) {
            at = rng() % values.size();
            left = 20;
            for (size_t i = 0; i < 20; i++) if (at + i >= values.size() || values[at + i] == 999) left = 0;
        }
        left--;
        return values[at++];
    };
    Sim x(B_);
    long cycles = 0, halts = 0;
    bool fresh = true;
    const clock_t t0 = clock();
    while (clock() - t0 < seconds * CLOCKS_PER_SEC) {
        if (fresh) { blocks.clear(); end = "01"; fresh = false; }
        if (blocks.size() > keep) blocks.erase(blocks.begin(), blocks.end() - keep);
        while (blocks.size() < keep) blocks.insert(blocks.begin(), blocks.size() ? (blocks[0] | 1) + 1 : 2);
        size_t even = 0;
        while (even < blocks.size() && blocks[even] % 2 == 0) even++;
        for (int i = 1; i <= last && i <= (int)even; i++) blocks[even - i] = 2 * (rng() % sizes);
        const long long n = std::max(5ll, 2 * ((long long)blocks.size() + reach()) + 1);
        write_start(x, blocks, end, n);
        cycles++;
        if (cycle(x)) { read_left(x, blocks, end); continue; }
        fresh = true;
        if (++halts <= 5) {
            printf("halts after %s steps: N = %lld, blocks", dec(x.steps).c_str(), n);
            for (int k : blocks) printf(" %d", k);
            printf(", end %s\n", end.c_str());
        }
    }
    printf("cycles %ld  halts %ld\n", cycles, halts);
}
#endif
