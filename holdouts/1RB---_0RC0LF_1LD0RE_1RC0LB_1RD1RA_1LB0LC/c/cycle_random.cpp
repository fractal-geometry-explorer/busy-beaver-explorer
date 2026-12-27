// Random cycle starts for 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC.
//
// A cycle start is: state B on the 0 of `0 1 (001)^N` with nothing after it, and on the left (nearest cell first)
// 1 1 1, blocks (011)^k 0111, and an end piece.  Every cycle is run cell by cell.
//
// usage: cycle_random SEED SECONDS BLOCKS N SIZE [CYCLES]
//   starts have fewer than BLOCKS blocks of even sizes below 2 SIZE, and an odd counter from 5 to 2 N + 3
//   without CYCLES: after every cycle the counter and the leading even blocks are drawn again; what stands on the
//     left beyond them (the end piece and what the cycle left there) is kept, up to 400 cells
//   with CYCLES: the machine is not touched; a new start is drawn after CYCLES cycles or 2,000,000 steps
// Prints the cycles that halt (the first 10) and the totals.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <vector>
using std::string;

static const int WR[6][2] = {{1, 1}, {0, 0}, {1, 0}, {1, 0}, {1, 1}, {1, 0}};
static const int MOVE[6][2] = {{1, 1}, {1, -1}, {-1, 1}, {1, -1}, {1, 1}, {-1, -1}};
static const int NEXT[6][2] = {{1, -1}, {2, 5}, {3, 4}, {2, 1}, {3, 0}, {1, 2}};

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: cycle_random SEED SECONDS BLOCKS N SIZE [CYCLES]\n"); return 2; }
    std::mt19937 rng(atoi(argv[1]));
    const double seconds = atof(argv[2]);
    const int blocks = atoi(argv[3]), nmax = atoi(argv[4]), size = atoi(argv[5]), keep = argc > 6 ? atoi(argv[6]) : 0;
    const int Z = 1 << 17;
    std::vector<unsigned char> t(Z, 0);
    string left;             // left side beyond the 1 1 1, nearest cell first
    int n = 0, age = 0;      // counter; cycles since the last draw
    long steps_run = 0, cycles = 0, halts = 0, total = 0;
    bool fresh = true;
    const clock_t t0 = clock();
    while (clock() - t0 < seconds * CLOCKS_PER_SEC) {
        if (keep && (age >= keep || steps_run > 2000000)) fresh = true;
        if (fresh) { left = "01"; age = 0; steps_run = 0; }
        if (fresh || !keep) {
            size_t i = 0;     // drop the leading even blocks and draw new ones
            while (true) {
                size_t j = i;
                while (left.compare(j, 6, "011011") == 0) j += 6;
                if (left.compare(j, 4, "0111")) break;
                i = j + 4;
            }
            string front;
            for (int k = rng() % blocks; k > 0; k--) {
                for (int e = rng() % size; e > 0; e--) front += "011011";
                front += "0111";
            }
            left = front + (left.size() - i > 400 ? "" : left.substr(i));
            n = 2 * (rng() % nmax) + 5;
            fresh = false;
        }
        age++;
        const string l = "111" + left;
        string r = "01";
        for (int i = 0; i < n; i++) r += "001";
        int p = Z / 2, lo = p - int(l.size()), hi = p + int(r.size()), q = 1;
        for (size_t j = 0; j < l.size(); j++) t[p - 1 - j] = l[j] - '0';
        for (size_t j = 0; j < r.size(); j++) t[p + j] = r[j] - '0';
        bool done = false, lost = false;
        long s = 0;
        while (!done && !lost) {
            const int a = t[p];
            if (s && q == 1 && !a && t[p + 1] && !t[p + 2] && !t[p + 3] && t[p + 4] && t[p - 1] && t[p - 2] && t[p - 3]) {
                int y = p + 2;
                while (!t[y] && !t[y + 1] && t[y + 2]) y += 3;
                if (std::find(t.begin() + y, t.begin() + std::max(hi, y) + 1, 1) == t.begin() + std::max(hi, y) + 1) {
                    n = (y - p - 2) / 3;
                    left.clear();
                    for (int z = p - 4; z >= lo; z--) left += char('0' + t[z]);
                    while (left.size() && left.back() == '0') left.pop_back();
                    done = true;
                    break;
                }
            }
            if (NEXT[q][a] < 0) break;
            t[p] = WR[q][a];
            const int d = MOVE[q][a];
            q = NEXT[q][a];
            p += d;
            lo = std::min(lo, p);
            hi = std::max(hi, p);
            s++;
            lost = p < 10 || p > Z - 10;
        }
        total += s;
        steps_run += s;
        cycles++;
        memset(&t[lo], 0, hi - lo + 1);
        if (!done) {
            if (!lost && ++halts <= 10) printf("halts after %ld steps: N = %d, left %s\n", s, n, l.c_str());
            fresh = true;
        }
    }
    printf("cycles %ld  steps %ld  halts %ld\n", cycles, total, halts);
}
