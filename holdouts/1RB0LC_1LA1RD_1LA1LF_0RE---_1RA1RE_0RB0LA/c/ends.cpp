// ends.cpp : log every visit of the head to the two ends of the tape.
//
//   g++ -O2 -o ends c/ends.cpp && ./ends START STEPS OUT [TOKENS]
//
// START is the start state on blank tape: A is this machine, B is 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB in a
// mirror.  With TOKENS (k1,k2,...) the run starts instead at  GL A> (01)^k1 0 (01)^k2 0 ...  (START is then A).
// A visit is counted when the head comes within 6 cells of an end after having been more than 14 cells away.
// OUT.L and OUT.R get three 64-bit numbers a visit: the step, the position of the end, and the last 60 cells at that
// end (end cell first) times 8 plus the state.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <string>
static const char *M = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";
static const char *GL = "10111110111110101010101010111011";
static uint8_t t[1 << 24];

int main(int argc, char **argv) {
    if (argc < 4) return fprintf(stderr, "usage: ends START STEPS OUT [TOKENS]\n"), 1;
    int s = argv[1][0] - 'A', next[12], write[12], move[12];
    const int64_t steps = (int64_t)atof(argv[2]), size = sizeof t;
    for (int i = 0; i < 12; i++) {
        const char *p = M + i / 2 * 7 + i % 2 * 3;
        next[i] = p[0] == '-' ? -1 : p[2] - 'A', write[i] = p[0] - '0', move[i] = p[1] == 'R' ? 1 : -1;
    }
    int64_t h = size / 2, lo = h, hi = h;
    if (argc > 4) {
        std::stringstream in(argv[4]);
        for (std::string k; std::getline(in, k, ',');) {
            for (int i = 0; i < atoi(k.c_str()); i++) t[hi + 1] = 1, hi += 2;
            hi++;
        }
        hi--, lo = h - 32;
        for (int i = 0; i < 32; i++) t[lo + i] = GL[i] - '0';
    }
    FILE *out[2] = {fopen((std::string(argv[3]) + ".L").c_str(), "wb"), fopen((std::string(argv[3]) + ".R").c_str(), "wb")};
    if (!out[0] || !out[1]) return perror(argv[3]), 1;
    bool away[2] = {false, false};
    for (int64_t k = 1; k <= steps; k++) {
        int i = s * 2 + t[h];
        if (next[i] < 0) return printf("HALT at step %lld\n", (long long)k), 0;
        t[h] = write[i], h += move[i], s = next[i];
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h < 64 || h > size - 64) return fprintf(stderr, "tape too short\n"), 1;
        for (int e = 0; e < 2; e++) {
            int64_t d = e ? hi - h : h - lo;
            if (d > 14) away[e] = true;
            if (d >= 6 || !away[e]) continue;
            away[e] = false;
            uint64_t w = 0;
            for (int j = 0; j < 60; j++) w = w << 1 | t[e ? hi - j : lo + j];
            int64_t rec[3] = {k, e ? hi : lo, (int64_t)(w << 3 | s)};
            fwrite(rec, 8, 3, out[e]);
        }
    }
}
