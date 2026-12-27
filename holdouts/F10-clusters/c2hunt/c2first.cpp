// First-block statistics of f-calls of the halving-marker machine.  At every sampled macro configuration with the
// head left of all ones, the tape is decoded into blocks of 10 and markers; we record the smallest first block that
// is followed by x| (the z3 form "a x | ...") or by y (the form "a y ..."), and the longest run of halvings.
#define main rle_main
#include "../../../tools/c/rleaccel.cpp"
#undef main
struct Tok { int g; i128 c; };   // g = gap (1 = block of c gaps), else marker gap g (c copies)
static vector<Tok> toks;
static i128 zeros; static bool seen1;
static void emit(i128 g) { if (!seen1) { seen1 = true; return; } if (!toks.empty() && toks.back().g == (int)(g > 9 ? 9 : g)) toks.back().c++; else toks.push_back(Tok{(int)(g > 9 ? 9 : g), 1}); }
static void emitrun1(i128 c) { if (c <= 0) return; if (!toks.empty() && toks.back().g == 1) toks.back().c += c; else toks.push_back(Tok{1, c}); }
static void feed(int s, i128 c) {
    if (c <= 0) return;
    if (s == 0) zeros += 2 * c;
    else if (s == 2) { emit(zeros); emitrun1(c - 1); zeros = 1; }
    else if (s == 1) { emit(zeros + 1); emitrun1(c - 1); zeros = 0; }
    else { emit(zeros); emit(0); for (i128 i = 1; i < c; i++) { emit(0); emit(0); } zeros = 0; }
}
int main(int argc, char **argv) {
    parse("1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---");
    long long n0 = atoll(argv[1]), n1 = atoll(argv[2]), stride = argc > 3 ? atoll(argv[3]) : 1; int verbose = argc > 4;
    Sim s(2, 1);
    long long gminx = 1LL << 62, gminy = 1LL << 62, argx = 0, argy = 0; double minratx = 1e9, minraty = 1e9; long long ratxn = 0, ratyn = 0;
    unsigned long long hx[70] = {0};
    bool fromstdin = n0 < 0; char line[100];
    for (long long n = n0; fromstdin ? (fgets(line, 100, stdin) && (n = atoll(line), true)) : n <= n1; n += stride) {
        s.L.clear(); s.R.clear(); s.L.push_back(Run{0, INF}); s.R.push_back(Run{0, INF}); if (n > 1) s.R.push_back(Run{1, (i128)(n - 1)});
        s.q = (2 << 2) | 1; s.d = -1; s.steps = U256(); s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
        uint64_t m0 = s.nmacro; long long minx = 1LL << 62, miny = 1LL << 62;
        while (true) {
            s.run(s.nmacro + 1);
            if (s.halted) { printf("%lld HALT\n", n); break; }
            if (s.nonhalt || s.overflow_ || s.nmacro - m0 > 500000000ULL) { printf("%lld STOP\n", n); break; }
            if (s.q == 5 && s.d == 1 && s.L.size() == 2 && s.L[1].sym == 3 && s.L[1].cnt == 1 && s.nmacro > m0 + 1 && (s.R.size() == 1 || (s.R.size() == 2 && s.R[1].sym == 1))) break;
            int back = s.q & 3;
            bool left = s.L.size() == 1 && (s.d == -1 || back == 0);
            if (!left) continue;
            toks.clear(); zeros = 0; seen1 = false;
            if (s.d == -1) feed(back, 1);
            for (size_t i = s.R.size(); i-- > 1;) { feed(s.R[i].sym, s.R[i].cnt); if (toks.size() > 40) break; }
            if (verbose) { printf("%lld q%d d%d:", n, s.q >> 2, s.d); for (auto &t : toks) printf(" %d^%lld", t.g, (long long)t.c); printf("\n"); }
            // first block followed by x then |   or by y
            size_t i = 0; long long a = 0;
            if (i < toks.size() && toks[i].g == 1) { a = (long long)toks[i].c; i++; }
            if (i == 1 && i < toks.size() && toks[i].g == 2 && toks[i].c == 1) { if (a < miny) miny = a; }
            if (i + 1 < toks.size() && toks[i].g == 3 && toks[i].c == 1 && toks[i + 1].g == 0) { if (a < minx) minx = a; }
        }
        if (fromstdin) printf("N %lld bits %.2f minx %lld miny %lld left %.2f\n", n, log2((double)n), minx, miny, log2((double)(minx < miny ? minx : miny) + 2));
        if (!fromstdin && n > 1000 && (double)(minx + 2) * 512 < n) printf("LOW %lld minx %lld miny %lld depth %.2f\n", n, minx, miny, log2((double)n / (minx + 2)));
        if (minx < gminx) { gminx = minx; argx = n; }
        if (miny < gminy) { gminy = miny; argy = n; }
        if (minx < (1LL << 62)) { double r = (double)minx / n; if (r < minratx) { minratx = r; ratxn = n; } int b = 0; double q = (double)n / (minx + 2); while (q >= 2) { q /= 2; b++; } hx[b]++; }
        if (miny < (1LL << 62)) { double r = (double)miny / n; if (r < minraty) { minraty = r; ratyn = n; } }
    }
    printf("# n %lld..%lld step %lld: min a in 'a x |' = %lld (n=%lld), min a in 'a y' = %lld (n=%lld); min a/n: x %.6g (n=%lld) y %.6g (n=%lld)\n# log2(n/(a+2)) hist:", n0, n1, stride, gminx, argx, gminy, argy, minratx, ratxn, minraty, ratyn);
    for (int b = 0; b < 70; b++) if (hx[b]) printf(" %d:%llu", b, hx[b]);
    printf("\n");
}
