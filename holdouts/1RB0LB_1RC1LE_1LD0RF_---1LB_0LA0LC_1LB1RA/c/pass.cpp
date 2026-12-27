// How a trip to the right of a cut and back depends on the cells beyond the cut.
//   g++ -O2 -o pass pass.cpp && ./pass
// For cuts every 97 cells: the state in which the head crosses the cut to the right, the 24 cells beyond it, and for trips that go more than
// 40 cells beyond the cut the state in which the head comes back and the next three cells.  For L = 6, 12, 18, 24 it prints how many trips do
// not give the commonest answer of their (state, first L cells), apart for trips whose cells 5 to 24 alternate
// ("1010...", as in the stretch BBBB at the right end) and for the others.
#include <cstdint>
#include <cstdio>
#include <map>
#include <utility>
#include <vector>
using namespace std;

static bool alternates(uint32_t cells) { return (cells & 0xFFFFF) == 0xAAAAA || (cells & 0xFFFFF) == 0x55555; }

int main() {
    const char *M = "1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA";
    int wr[12], mv[12], to[12];
    for (int i = 0; i < 12; i++) {
        const char *e = M + i / 2 * 7 + i % 2 * 3;
        wr[i] = e[0] == '1', mv[i] = e[1] == 'R' ? 1 : -1, to[i] = e[0] == '-' ? -1 : e[2] - 'A';
    }
    const int N = 400000, W = 24, FAR = 44;
    struct Trip { bool on = false, far = false; int state = 0; uint32_t cells = 0; };
    vector<char> t(N, 0);
    vector<int> cut(N, -1);
    vector<Trip> trip;
    for (int d = -3000; d <= 3000; d += 97) cut[N / 2 + d] = trip.size(), trip.push_back({});
    map<pair<int, uint32_t>, map<int, long>> seen;
    int p = N / 2, q = 0;
    for (long n = 0; n < 80000000; n++) {
        int i = 2 * q + t[p], from = p;
        if (to[i] < 0) { puts("halt"); return 1; }
        t[p] = wr[i], p += mv[i], q = to[i];
        if (mv[i] > 0) {
            if (cut[p] >= 0) {
                uint32_t k = 0;
                for (int j = 0; j < W; j++) k = 2 * k + t[p + j];
                trip[cut[p]] = {true, false, q, k};
            }
            if (cut[p - FAR] >= 0) trip[cut[p - FAR]].far = true;
        } else if (cut[from] >= 0) {
            Trip &x = trip[cut[from]];
            if (x.on && x.far && n > 5000000) seen[{x.state, x.cells}][8 * q + 4 * t[from] + 2 * t[from + 1] + t[from + 2]]++;
            x.on = false;
        }
    }
    for (int L = 6; L <= W; L += 6) {
        map<pair<int, uint32_t>, map<int, long>> g[2];
        for (auto &a : seen)
            for (auto &b : a.second) g[alternates(a.first.second)][{a.first.first, a.first.second >> (W - L)}][b.first] += b.second;
        printf("L = %2d", L);
        for (int s = 0; s < 2; s++) {
            long all = 0, odd = 0;
            for (auto &a : g[s]) {
                long sum = 0, top = 0;
                for (auto &b : a.second) sum += b.second, top = max(top, b.second);
                all += sum, odd += sum - top;
            }
            printf("   %s: %ld of %ld trips differ", s ? "1010... cells" : "other cells", odd, all);
        }
        puts("");
    }
}
