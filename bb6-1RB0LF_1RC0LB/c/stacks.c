/* stacks: the loop `srun` of lean/Stacks.lean in C, to write the way points of a long run for lean/StacksRun.lean.
 *
 *   stacks ROUNDS PIECES A > lean/StacksData.lean    way points every ROUNDS rounds of the loop, PIECES of them
 *   stacks ROUNDS PIECES D > lean/StacksDataD.lean   the same for the table started in state D on blank tape, which is
 *                                                    the machine 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF
 *
 * State: a lower bound c for the machine's steps, the open segment u, the crossed segments S (top at S[ns-1]) and the
 * word ahead W of segments m<g>, the last segment at W[0] with g = -1.  Nothing here has to be trusted: Lean runs every
 * piece again.  The program stops with status 3 if the run gets stuck, which would be a halt. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define CAP (1 << 22)
typedef struct { int32_t m, g; } seg;
static int32_t S[CAP];
static seg W[CAP];

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: stacks ROUNDS PIECES A|D\n"); return 1; }
    int64_t rounds = (int64_t)strtod(argv[1], 0);
    int pieces = atoi(argv[2]);
    int64_t c = 0, ns = 0, nw = 0;
    int32_t u = 0;
    int d = argv[3][0] == 'D';
    W[nw++] = (seg){d ? 0 : 1, -1};
    if (!d) W[nw++] = (seg){1, 0};
    printf("import Stacks\n\n/-! Way points of the run of `Stacks.lean` started in state %s, written by `c/stacks.c`: one every %lld\nrounds. -/\n\n"
           "namespace BB6e\n\nopen Word\n\ndef way%sRounds : Nat := %lld\n\ndef way%s : List SC := [\n",
           d ? "D" : "A", (long long)rounds, d ? "D" : "", (long long)rounds, d ? "D" : "");
    for (int p = 0; p < pieces; p++) {
        for (int64_t t = 0; t < rounds; t++) {
            seg *w = &W[nw - 1];
            int64_t m = w->m;
            int32_t g = w->g;
            if (g == 1) { c += 2 * m + 3; S[ns++] = u; u = m; nw--; }
            else if (g == 0) {
                if (m == 0) { fprintf(stderr, "stuck after %lld steps\n", (long long)c); return 3; }
                seg *y = w - 1;
                c += 1;
                if (y->g == -1 && y->m == 0) { y->m = u + 2; nw--; }
                else {
                    if (y->m == 0) { fprintf(stderr, "stuck after %lld steps\n", (long long)c); return 3; }
                    y->m--;
                    *w = (seg){u + 2, m - 1};
                }
                u = 0;
            } else if (ns == 0) {
                c += 4 * m + 2 * u + 21;
                if (g > 0) w->g -= 2;
                W[nw++] = (seg){1, u + 1};
                u = 0;
            } else {
                int64_t j = S[--ns];
                if (g == -1) { c += 4 * m + 2 * u + 2 * j + 23; W[nw++] = (seg){j + 2, u + 1}; u = 0; }
                else if (u == 0) {
                    if (g >= 4) { c += 8 * m + 6 * j + 57; w->g -= 4; W[nw++] = (seg){2, j + 3}; }
                    else { c += 4 * m + 4 * j + 30; w->g -= 2; S[ns++] = 0; u = j + 2; }
                } else if (u == 2) {
                    w->g -= 2;
                    if (ns == 0) { c += 4 * m + 2 * j + 27; W[nw++] = (seg){j + 2, 3}; u = 0; }
                    else { int64_t i = S[ns - 1]; c += 4 * m + 8 * j + 4 * i + 72; S[ns - 1] = 0; S[ns++] = i + 2; u = j + 2; }
                } else { c += 4 * m + 2 * u + 2 * j + 23; w->g -= 2; W[nw++] = (seg){j + 2, u + 1}; u = 0; }
            }
        }
        if (ns > CAP / 2 || nw > CAP / 2) { fprintf(stderr, "stacks full\n"); return 2; }
        printf("  ⟨%lld, %d, [", (long long)c, u);
        for (int64_t i = ns - 1; i >= 0; i--) printf(i ? "%d, " : "%d", S[i]);
        printf("],\n    ");
        for (int64_t i = nw - 1; i > 0; i--) printf("seg %d %d <| ", W[i].m, W[i].g);
        printf("last %d⟩%s\n", W[0].m, p + 1 < pieces ? "," : "]");
        fflush(stdout);
    }
    printf("\nend BB6e\n");
    return 0;
}
