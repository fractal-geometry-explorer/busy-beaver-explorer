// The first gates of the run from state D, round by round, through every change of the front.
//
//   g++ -O2 -o fronts c/fronts.cpp
//   ./fronts ROUNDS $(python3 py/gatewise.py --front 1944 9)
//
// A visit carries things to the right only and comes back unless the machine halts.  So the first gates move the same
// way whatever stands behind them, as long as the run goes on, and the program follows them alone: the operations that
// leave the last one are dropped.  The rules are those of lean/NestRun.lean (gates), lean/RoundD.lean (rounds of an even
// and of an odd front) and lean/FrontChange.lean (changes of an even front).  It stops when none of them fits.
//
// Input: the front K, then words, flag and joint (0 nothing, 1 the marker, 2 to 4 the waiting phases) of each gate.
// Every change costs two gates.
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <vector>

typedef long long Int;

struct Block { Int visits, off, more, on; };      // visits, words off, more visits, words on

struct Gate {
    Int n;
    int flag, joint;
    bool waiting = false;                         // is there a block that has not been worked off?
    Block block{};
};

std::deque<Gate> gates;
Int rounds_done = 0;

void show(const char *what, Int front) {
    printf("%-7s round %lld, front %lld:", what, rounds_done, front);
    for (auto &g : gates) printf(" (%lld,%d,%d)", g.n, g.flag, g.joint);
    printf("\n");
}

[[noreturn]] void stop(const char *why, size_t i) {
    printf("no rule in round %lld: %s, gate %zu (%lld,%d,%d)\n", rounds_done + 1, why, i + 1, gates[i].n, gates[i].flag, gates[i].joint);
    exit(0);
}

void work(size_t i, Block b);
void marker(size_t i);

void settle(size_t i) {
    if (i < gates.size() && gates[i].waiting) {
        gates[i].waiting = false;
        work(i, gates[i].block);
    }
}

// Give a block to gate i; blocks in a row become one.
void give(size_t i, Block b) {
    if (i >= gates.size()) return;
    Gate &g = gates[i];
    Block &a = g.block;
    if (!g.waiting) { g.waiting = true; a = b; }
    else if (a.off == 0 && a.on == 0) a = {a.visits + a.more + b.visits, b.off, b.more, b.on};
    else if (b.off <= a.on) { a.more += b.visits + b.more; a.on += b.on - b.off; }
    else { a.off += b.off - a.on; a.more += b.visits + b.more; a.on = b.on; }
}

void give_marker(size_t i) {
    if (i >= gates.size()) return;
    settle(i);
    marker(i);
}

void marker(size_t i) {
    Gate &g = gates[i];
    if (g.joint || g.n < 1) stop("a marker", i);
    give(i + 1, {0, 1, g.flag ? (g.n + 1) / 2 : g.n / 2 + 1, 0});
    if ((g.n + g.flag) % 2) { g.n += 2; g.flag = 0; g.joint = 2; }
    else { g.n += 1; g.flag = 1; g.joint = 1; }
}

void work(size_t i, Block b) {
    Gate &g = gates[i];
    if (g.n < b.off + 1) stop("too few words to give off", i);
    g.n -= b.off;
    Int t = b.visits + b.more;
    for (; t && g.joint; t--) {
        if (g.flag) g.flag = 0;
        else if (g.joint == 1) { give_marker(i + 1); g.joint = 0; g.flag = 1; }
        else if (g.joint == 2) { give(i + 1, {0, 1, 0, 0}); g.joint = 3; }
        else if (g.joint == 3) g.joint = 4;
        else { give(i + 1, {1, 0, 0, 0}); g.joint = 1; g.flag = 1; }
    }
    if (t) {
        give(i + 1, {g.flag ? t / 2 : (t + 1) / 2, 0, 0, 0});
        g.flag ^= t & 1;
    }
    g.n += b.on;
}

// The table `cases` of lean/FrontChange.lean: K % 8, m % 2, the flag, s, and the groups (words off, visits as a form in
// K / 8 - 5 and (m - 10) / 2).
struct Case { int r, e, flag, s; std::vector<std::vector<Int>> groups; };
const std::vector<Case> CASES = {
    {0,0,0,7,{{2,7,0,1},{2,8,1,1},{2,7,1,1},{1,7,1,1},{2,10,1,1},{1,8,1,1},{2,5,0,1},{1,22,4,1}}},
    {0,0,1,6,{{1,6,0,1},{2,9,1,1},{1,6,1,1},{2,8,1,1},{2,8,1,1},{2,8,1,1},{1,3,0,1},{1,23,4,1}}},
    {0,1,0,5,{{1,7,0,1},{1,9,1,1},{2,8,1,1},{2,7,1,1},{1,8,1,1},{1,9,1,1},{1,4,0,1},{2,24,4,1},{1,25,4,1}}},
    {0,1,1,7,{{2,7,0,1},{1,8,1,1},{1,8,1,1},{1,8,1,1},{1,9,1,1},{2,9,1,1},{2,3,0,1},{2,23,4,1},{2,27,4,1},{1,26,4,1}}},
    {2,0,0,4,{{2,7,0,1},{1,8,1,1},{1,9,1,1},{1,4,0,1},{2,24,4,1},{1,25,4,1}}},
    {2,0,1,6,{{1,6,0,1},{1,9,1,1},{2,9,1,1},{2,3,0,1},{2,23,4,1},{2,27,4,1},{1,26,4,1}}},
    {2,1,0,4,{{1,7,0,1},{2,10,1,1},{1,8,1,1},{2,5,0,1},{1,22,4,1}}},
    {2,1,1,5,{{2,7,0,1},{2,9,1,1},{2,9,1,1},{1,4,0,1},{1,24,4,1}}},
    {4,0,0,4,{{2,7,0,1},{1,8,1,1},{1,8,1,1},{1,8,1,1},{1,9,1,1},{2,9,1,1},{1,2,0,1},{1,24,4,1}}},
    {4,0,1,5,{{1,6,0,1},{1,9,1,1},{2,8,1,1},{2,7,1,1},{1,8,1,1},{1,9,1,1},{2,4,0,1},{1,23,4,1}}},
    {4,1,0,9,{{1,7,0,1},{2,10,1,1},{1,7,1,1},{2,9,1,1},{2,9,1,1},{2,9,1,1},{2,4,0,1},{2,26,4,1},{2,30,4,1},{1,29,4,1}}},
    {4,1,1,7,{{2,7,0,1},{2,9,1,1},{2,8,1,1},{1,8,1,1},{2,11,1,1},{1,9,1,1},{1,5,0,1},{2,27,4,1},{1,28,4,1}}},
    {6,0,0,8,{{2,7,0,1},{2,9,1,1},{2,9,1,1},{2,4,0,1},{2,26,4,1},{2,30,4,1},{1,29,4,1}}},
    {6,0,1,4,{{1,6,0,1},{2,10,1,1},{1,8,1,1},{1,4,0,1},{2,26,4,1},{1,27,4,1}}},
    {6,1,0,3,{{1,7,0,1},{1,10,1,1},{2,10,1,1},{1,3,0,1},{1,25,4,1}}},
    {6,1,1,4,{{2,7,0,1},{1,9,1,1},{1,10,1,1},{2,5,0,1},{1,24,4,1}}},
};

Int change(Int K) {
    Int m = gates[1].n;
    if (gates[0].flag || gates[0].joint || gates[1].joint || m < 10 || K < 40) stop("a change of the front", 0);
    for (auto &c : CASES)
        if (c.r == K % 8 && c.e == m % 2 && c.flag == gates[1].flag) {
            gates.erase(gates.begin(), gates.begin() + 2);
            for (size_t j = 0; j < c.groups.size(); j++) {
                auto &x = c.groups[j];
                if (j) give_marker(0);
                give(0, {0, x[0], x[1] + x[2] * (K / 8 - 5) + x[3] * ((m - 10) / 2), 0});
            }
            for (size_t i = 0; i < gates.size(); i++) settle(i);
            return K + m + c.s;
        }
    abort();
}

int main(int argc, char **argv) {
    if (argc < 9 || argc % 3) {
        fprintf(stderr, "usage: fronts ROUNDS K WORDS FLAG JOINT WORDS FLAG JOINT ...\n");
        return 1;
    }
    Int last = atoll(argv[1]), K = atoll(argv[2]);
    for (int i = 3; i < argc; i += 3) gates.push_back({atoll(argv[i]), atoi(argv[i + 1]), atoi(argv[i + 2])});
    show("start", K);
    while (rounds_done < last) {
        if (K % 2 == 0 && gates[0].n == 1) {
            for (size_t i = 0; i < gates.size(); i++) settle(i);
            if (gates.size() < 3) break;
            show("before", K);
            K = change(K);
            show("change", K);
        }
        Int i = (K - 8) / 2;
        give(0, {1, 0, 0, 0});
        give_marker(0);
        if (K % 2) give(0, {0, 1, i + 3, 0});
        else {
            for (int j = 0; j < 2; j++) {
                give(0, {0, 1, i + 3 - j, 1});
                give(0, {0, 2, 1, 0});
                give_marker(0);
            }
            give(0, {0, 1, i + 2, 1});
            give(0, {0, 1, 0, 0});
            K += 2;
        }
        settle(0);
        rounds_done++;
    }
    for (size_t i = 0; i < gates.size(); i++) settle(i);
    show("end", K);
}
