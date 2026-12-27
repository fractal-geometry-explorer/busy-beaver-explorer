// In which round do random tapes halt?  Table 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---.
//
//   junk SEED SECONDS NMAX PIECES ROUNDS
// starts at  0 A> (10)^n  and a random tail of up to PIECES pieces (digits, seas, loose cells 0 and 1), n up to NMAX,
// follows each tape for ROUNDS reset sweeps or 3,000,000 single steps (many ticks at once, fastcfg.cpp), and prints how
// many halt in each round, with the shortest example.
#define main fastcfg_main
#include "fastcfg.cpp"
#undef main
#define S_next(s, a) (::S[s][a])
#include <cmath>
#include <ctime>
#include <random>
#include <string>

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "junk SEED SECONDS NMAX PIECES ROUNDS\n"); return 1; }
    std::mt19937_64 g(atoi(argv[1]));
    double seconds = atof(argv[2]), nmax = atof(argv[3]);
    int pieces = atoi(argv[4]); ll rounds = atoll(argv[5]), tapes = 0;
    std::vector<ll> halts(rounds + 1), alive(rounds + 1);
    std::vector<std::string> example(rounds + 1);
    static const char *digit[] = {"0001", "0011", "0010"};
    for (time_t t0 = time(0); difftime(time(0), t0) < seconds;) for (int rep = 0; rep < 100; rep++) {
        ll n = std::max(1LL, (ll)exp((g() >> 11) * 0x1p-53 * log(nmax)));
        std::string tail;
        for (int i = 1 + g() % pieces; i > 0; i--) {
            int x = g() % 8;
            if (x < 3) tail += digit[g() % 3];
            else if (x < 6) for (int w = g() % 5; w > 0; w--) tail += "01";
            else tail += x == 6 && g() % 2 ? "0" : "1";
        }
        tapes++;
        Stack L, R;
        for (size_t i = tail.size(); i-- > 0;) R.pushbit(tail[i] - '0');
        R.pushbit(0); if (n > 1) R.pushblock(n - 1);
        int cur = 1, s = 0; ll steps = 0, ticks = 0, nr = 0; bool halted = false;
        for (;;) {
            if (S_next(s, cur) < 0) { halted = true; break; }
            if (s == 4 && cur == 0) {
                bool zero = true;
                for (ll x : L.v) if (x) { zero = false; break; }
                if (zero) { L.v.clear(); alive[nr++]++; if (nr >= rounds || steps > 3000000) break; }
                big cost = 0;
                if (bulkticks(L, R, ticks, cost) > 0) continue;
            }
            int w = ::W[s][cur], d = Dm[s][cur]; s = S_next(s, cur); steps++;
            if (d > 0) {
                L.pushbit(w);
                if (s == 0) while (R.topblock()) { ll q = R.v.back() - 1; R.v.pop_back(); L.pushblock(q); }
                cur = R.pop();
            } else {
                R.pushbit(w);
                if (s == 3) while (L.topblock()) { ll q = L.v.back() - 1; L.v.pop_back(); R.pushblock(q); }
                cur = L.pop();
            }
        }
        if (!halted) continue;
        halts[nr]++;
        std::string e = "n = " + std::to_string(n) + ", tail " + tail;
        if (example[nr].empty() || e.size() < example[nr].size()) example[nr] = e;
    }
    printf("%lld tapes\n", tapes);
    for (ll i = 0; i < rounds; i++)
        if (halts[i]) printf("round %lld: %lld halt, %lld go on; %s\n", i + 1, halts[i], alive[i], example[i].c_str());
}
