// How many cuts does the run make between two single tapes? A cut of a block M (the 3 : 1 cut, bounce in bmap.h) reads M mod 4,
// two binary digits, so after 39 cuts as many digits have been read as a size below 2^78 has.
// Takes SAMPLES random sizes between H/2 and H, H = 294732277761814256673903, and prints how the number of cuts is spread.
//
// usage: cuts [SAMPLES] [SEED]        build: g++ -O3 -march=native -o cuts cuts.cpp
#define BIG
#include "bmap.h"
#include <algorithm>
#include <random>
#include <vector>

int main(int argc, char **argv) {
    const int samples = argc > 1 ? atoi(argv[1]) : 2000000;
    std::mt19937_64 random(argc > 2 ? atoi(argv[2]) : 5);
    const Num H = (Num)294732277761814 * 1000000000 + 256673903;
    std::vector<int> cuts;
    double gain = 0;
    long halts = 0, lost = 0;
    for (int i = 0; i < samples; i++) {
        const unsigned __int128 r = (unsigned __int128)random() << 64 | random();
        const Num n = H / 2 + (Num)(r % (unsigned __int128)(H / 2));
        State<Num> s;
        start(s, n);
        int c = 0, k = 0;
        for (; k < 2000000; k++) {
            const bool cut = s.q == 3 && !s.R.at(0) && !s.R.at(1) && s.R.at(2) + s.L.at(0) >= 8;
            step(s);
            if (cut && s.q == 1) c++;
            if (s.q >= HALT) { halts++; break; }
            if (single(s)) { gain += double(s.R.a[0] - n); break; }
        }
        if (k == 2000000) lost++;
        cuts.push_back(c);
    }
    std::sort(cuts.begin(), cuts.end());
    printf("%d sizes: %ld halt, %ld not back, mean gain %.2f, cuts: median %d, largest %d\n", samples, halts, lost, gain / samples,
           cuts[samples / 2], cuts.back());
    for (int t = 39; t < cuts.back(); t += 39)
        printf("more than %3d cuts: %ld\n", t, long(cuts.end() - std::upper_bound(cuts.begin(), cuts.end(), t)));
}
