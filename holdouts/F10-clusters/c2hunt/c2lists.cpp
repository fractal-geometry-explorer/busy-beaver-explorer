// The exact accelerator started on an arbitrary block list of 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---, for
// checking the list model (model.py) at block lengths far beyond what a step-by-step run can reach.
// stdin: one list per line, tokens separated by spaces: a number k (a run of k units 10), or | y x.  The head starts
// in state C two cells left of the first 1 (the model's EV2 state).  stdout, one line per list: the number of ones
// of the next single tape, or HALT, or STOP (accelerator limit).
#define main rle_main
#include "../../../tools/c/rleaccel.cpp"
#undef main
static vector<Run> out; static int carry = -1;
static void push(int sym, i128 c) { if (c <= 0) return; if (!out.empty() && out.back().sym == sym) out.back().cnt += c; else out.push_back(Run{sym, c}); }
static void bit(int b) { if (carry < 0) carry = b; else { push(carry * 2 + b, 1); carry = -1; } }
static void block(i128 k) { if (k <= 0) return; if (carry < 0) push(1, k); else { push(carry * 2, 1); push(2, k - 1); carry = 1; } }
int main() {
    parse("1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---");
    Sim s(2, 1); char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        out.clear(); carry = -1;
        for (char *t = strtok(line, " \n"); t; t = strtok(0, " \n")) {
            if (*t == '|') bit(1); else if (*t == 'y') { bit(0); bit(0); bit(1); } else if (*t == 'x') { bit(0); bit(0); bit(0); bit(1); }
            else block((i128)atoll(t));
        }
        if (carry >= 0) bit(0);
        s.L.clear(); s.R.clear(); s.L.push_back(Run{0, INF}); s.R.push_back(Run{0, INF});
        for (size_t i = out.size(); i-- > 0; ) s.R.push_back(out[i]);
        s.q = (2 << 2) | 1; s.d = -1; s.steps = U256(); s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
        uint64_t m0 = s.nmacro; const char *res = 0; i128 m = 0;
        while (true) {
            s.run(s.nmacro + 1);
            if (s.halted) { res = "HALT"; break; }
            if (s.nonhalt || s.overflow_) { res = "STOP"; fprintf(stderr, "stop: %s\n", s.nonhalt ? s.nonhalt : "overflow"); break; }
            if (s.q == 5 && s.d == 1 && s.L.size() == 2 && s.L[1].sym == 3 && s.L[1].cnt == 1 && s.nmacro > m0 + 1
                && (s.R.size() == 1 || (s.R.size() == 2 && s.R[1].sym == 1))) { m = s.R.size() == 1 ? 1 : s.R[1].cnt + 1; break; }
            if (s.q == 2 && s.d == -1 && s.L.size() == 1 && s.R.size() == 2 && s.R[1].sym == 2 && s.nmacro > m0 + 1) { m = s.R[1].cnt; break; }   // the same on the other pair phase
            if (s.nmacro - m0 > 20000000ULL) { res = "STOP"; fprintf(stderr, "macro limit\n"); break; }
        }
        if (res) puts(res); else printf("%lld\n", (long long)m);
        fflush(stdout);
    }
    return 0;
}
