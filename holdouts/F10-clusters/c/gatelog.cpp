// Log the left end of the tape every time the head enters the blank on the left, in the accelerated run of
// tools/c/rleaccel.cpp (same simulator, same limits: run lengths < 2^100, steps < 2^250).
// usage: gatelog MACHINE K MAX_MACRO [NRUNS]     output: macro log10steps state | the NRUNS runs nearest the left end
// build: g++ -O2 -std=c++17 -I<repo>/tools/c -o gatelog gatelog.cpp
#define main rleaccel_main
#include "rleaccel.cpp"
#undef main
int main(int argc, char **argv) {
    if (argc < 4 || !parse(argv[1])) return 1;
    Sim s(atoi(argv[2]), 0); uint64_t mx = strtoull(argv[3], 0, 10); size_t nr = argc > 4 ? atoi(argv[4]) : 40;
    while (s.nmacro < mx && s.live()) {
        s.run(s.nmacro + 1);
        if (!s.live()) break;
        if (s.d == -1 && s.L.size() == 1) {
            printf("%llu %.4f %c |", (unsigned long long)s.nmacro, log10(s.steps.dbl() + 1), 'A' + s.base_state());
            size_t n = s.R.size() - 1, k = n < nr ? n : nr;
            for (size_t i = 0; i < k; i++) { const Run &r = s.R[s.R.size() - 1 - i]; printf(" %d:%s", r.sym, dec((u128)r.cnt).c_str()); }
            puts(k == n ? " end" : " ...");
        }
    }
    printf("# stop macro %llu steps %s cells %s %s\n", (unsigned long long)s.nmacro, dec(s.steps).c_str(), dec(s.width()).c_str(),
           s.halted ? "HALT" : s.nonhalt ? s.nonhalt : s.overflow_ ? "OVERFLOW" : "limit");
}
