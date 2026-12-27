/* forms.cpp: which forms do the newest blocks take at the left-end visits where the old blocks have u = R mod 4^M ?

   The small list of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- (left_event in py/list_model.py): every u loses 1 per visit, every second visit
   adds a block, an empty block multiplies everything on its right by 4.

   usage: g++ -O2 -march=native -o /tmp/forms c/forms.cpp
          /tmp/forms fresh UX VISITS AGE M R      from an empty list with a last block of UX; ALL blocks older than AGE must have u = R mod 4^M
          /tmp/forms run 0 VISITS AGE M R         the own run from visit 225,750 of the right end, with its first blocks; the last three old ones must

   Output: one line per form (the blocks of age at most WINDOW, 60 if not given, with exact u below 4096): count | width,u,age of every block kept, an example.
   Blocks too large to run out within VISITS are marked: they keep u mod 2^64, and only the last such old one is kept. */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
struct Block { uint64_t u; long born; int width; bool large; };      // width: of the digit on its right

int main(int argc, char **argv) {
    if (argc != 7 && argc != 8) { fprintf(stderr, "usage: forms fresh|run UX VISITS AGE M R [WINDOW]\n"); return 1; }
    long window = argc == 8 ? atol(argv[7]) : 60;
    bool run = !strcmp(argv[1], "run");
    uint64_t ux = strtoull(argv[2], 0, 10);
    long visits = atol(argv[3]), age = atol(argv[4]);
    uint64_t mod = 1ULL << (2 * atoi(argv[5])), want = strtoull(argv[6], 0, 10) % mod, large = 8 * visits;
    std::vector<Block> b;
    long first = run ? 192 : -1, lead = -1, ended = 0, hits = 0;        // first < 0: no first block (it never ends)
    int width0 = 3;                                                     // of the digit behind the first block
    if (run) { uint64_t u[] = {192, 448, 88, 112, 32}; int w[] = {1, 2, 2, 1, 0}; for (int i = 0; i < 5; i++) b.push_back({u[i], 0, w[i], false}); }
    std::map<std::string, std::pair<long, std::string>> forms;
    auto four = [&](Block &x) { x.u *= 4; if (x.u >= large) x.large = true; };
    for (long n = 1; n <= visits; n++) {
        ux++;
        size_t from = 0;                                                // the block behind a digit that is being used up waits
        if (run && lead < 0) first--;
        if (lead > 0) { lead--; from = 1; }
        for (size_t i = from; i < b.size(); i++) b[i].u--;
        if (n % 2 == 0) { b.push_back({ux, n, 0, false}); ux = 0; }
        if (lead == 0) {
            if (b[0].large) { puts("the next first block is too large"); return 1; }
            first = 3 * (long)b[0].u - (3 * width0 + 1) / 2; width0 = b[0].width; b.erase(b.begin()); lead = -1; from = 0; ended++;
        }
        int z = 0; size_t j = from;
        for (size_t i = from; i < b.size(); i++) {
            Block x = b[i];
            if (!x.large && x.u == 0) { z++; (j ? b[j - 1].width : width0) += x.width + 1; continue; }
            for (int k = 0; k < z; k++) four(x);
            b[j++] = x;
        }
        b.resize(j); ux <<= 2 * z;
        if (run && lead < 0 && first == 0) {
            if (width0 % 2 == 0) { puts("even width"); return 1; }
            lead = 2 * width0 + 1; ux *= 4;
            for (size_t i = 1; i < b.size(); i++) four(b[i]);
        }
        size_t old = 0; while (old < b.size() && n - b[old].born >= age) old++;
        size_t keep = old; for (size_t i = 0; i < old; i++) if (b[i].large) keep = i;
        j = 0; for (size_t i = 0; i < b.size(); i++) if (!(b[i].large && i < keep)) b[j++] = b[i];
        old -= b.size() - j; b.resize(j);
        if (n <= 8 * age || n % 2 || !old) continue;
        bool agree = true;
        for (size_t i = run && old > 3 ? old - 3 : 0; i < old; i++) agree &= b[i].u % mod == want;
        if (!agree) continue;
        hits++;
        std::string key, all; char q[96];
        for (auto &x : b) {
            uint64_t u = x.large ? (x.u & ((1ULL << 40) - 1)) | 1ULL << 40 : x.u;
            snprintf(q, sizeof q, "%d,%llu,%ld ", x.width, (unsigned long long)u, n - x.born); all += q;
            if (n - x.born <= window) { snprintf(q, sizeof q, "%d,%llu,%ld ", x.width, u > 4096 ? 0ULL : (unsigned long long)u, n - x.born); key += q; }
        }
        auto &f = forms[key]; if (!f.first++) f.second = all;
    }
    fprintf(stderr, "%ld visits with the remainder, %zu forms, %ld first blocks ended\n", hits, forms.size(), ended);
    std::vector<std::pair<long, std::string>> l; for (auto &f : forms) l.push_back(f.second);
    std::sort(l.rbegin(), l.rend());
    for (auto &f : l) printf("%ld | %s\n", f.first, f.second.c_str());
}
