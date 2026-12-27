// Random descent into the classes of n (mod 2^m) on which the increment j(n) = (f(n) - n)/3 is not yet decided.
// At each depth the next binary digit is chosen at random among the children that still look undecided (j differs
// for different higher digits).  Every f evaluated is checked for a halt.  usage: deep SEED WALKS MAXBITS
#define main rle_main
#include "../../../tools/c/rleaccel.cpp"
#undef main
static Sim *sp; static unsigned long long nev = 0, nhalt = 0, nlim = 0, maxj = 0;
static uint64_t rs;
static uint64_t rnd() { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static string d128(i128 x) { return dec(U256::of(x)); }
// returns j, or -2 halt, -3 other
static long long J(i128 n) {
    Sim &s = *sp; nev++;
    s.L.clear(); s.R.clear(); s.L.push_back(Run{0, INF}); s.R.push_back(Run{0, INF}); if (n > 1) s.R.push_back(Run{1, n - 1});
    s.q = (2 << 2) | 1; s.d = -1; s.steps = U256(); s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
    uint64_t m0 = s.nmacro;
    while (true) {
        s.run(s.nmacro + 1);
        if (s.halted) { nhalt++; printf("HALT n=%s steps=%s\n", d128(n).c_str(), dec(s.steps).c_str()); fflush(stdout); return -2; }
        if (s.nonhalt || s.overflow_) { nlim++; printf("STOP n=%s %s\n", d128(n).c_str(), s.nonhalt ? s.nonhalt : "overflow"); return -3; }
        if (s.q == 5 && s.d == 1 && s.L.size() == 2 && s.L[1].sym == 3 && s.L[1].cnt == 1 && s.nmacro > m0 + 1 && (s.R.size() == 1 || (s.R.size() == 2 && s.R[1].sym == 1))) {
            i128 res = s.R.size() == 1 ? 1 : s.R[1].cnt + 1; i128 dl = res - n;
            if (dl <= 0 || dl % 3) { printf("ODD n=%s f=%s\n", d128(n).c_str(), d128(res).c_str()); return -3; }
            if ((unsigned long long)(dl / 3) > maxj) maxj = dl / 3;
            return (long long)(dl / 3);
        }
        if (s.nmacro - m0 > 200000000ULL) { nlim++; printf("LIMIT n=%s\n", d128(n).c_str()); return -3; }
    }
}
static bool undecided(i128 r, int m, int top) {   // does j vary over n = r + 2^m t ?
    long long j0 = J(r);
    for (int i = 0; i < 6; i++) {
        i128 t = i < 2 ? i + 1 : (((i128)rnd() << 64) | rnd());
        if (top - m < 127) t &= (((i128)1 << (top - m)) - 1); 
        if (t == 0) t = 1;
        if (J(r + (t << m)) != j0) return true;
    }
    return false;
}
int main(int argc, char **argv) {
    parse("1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---");
    rs = strtoull(argv[1], 0, 10) * 0x9E3779B97F4A7C15ULL + 1; int walks = atoi(argv[2]), maxbits = atoi(argv[3]), top = maxbits + 6;
    Sim s(2, 1); sp = &s;
    unsigned long long depthhist[130] = {0}, jdeep[200] = {0};
    for (int w = 0; w < walks; w++) {
        i128 r = 0; int m = 0;
        while (m < maxbits) {
            int b = rnd() & 1; bool ok = false;
            for (int k = 0; k < 2 && !ok; k++, b ^= 1) { i128 r2 = r + ((i128)b << m); if (r2 > 0 && undecided(r2, m + 1, top)) { r = r2; ok = true; } }
            if (!ok) break;
            m++;
        }
        depthhist[m]++;
        if (m == maxbits) { if (getenv("TIPS")) printf("TIP %s\n", d128(r).c_str()); long long j = J(r); if (j >= 0) jdeep[j < 199 ? j : 199]++; }
    }
    printf("# walks %d maxbits %d evals %llu halts %llu stops %llu maxj %llu\n# depth reached:", walks, maxbits, nev, nhalt, nlim, maxj);
    for (int i = 0; i <= maxbits; i++) if (depthhist[i]) printf(" %d:%llu", i, depthhist[i]);
    printf("\n# j at full depth:"); for (int i = 0; i < 200; i++) if (jdeep[i]) printf(" %d:%llu", i, jdeep[i]);
    printf("\n");
}
