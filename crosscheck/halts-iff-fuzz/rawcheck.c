/* Raw two-symbol Turing machine runs against target configurations (crosscheck/halts-iff-fuzz).

   usage: rawcheck < commands        one answer line per T / H command

   commands (cells are strings of 0/1, "-" for none; LEFT lists the cells left of the head nearest first,
   RIGHT starts with the cell under the head; everything beyond is blank):
     M <machine in standard text form>
     S <state> <LEFT> <RIGHT>            set the configuration, step count 0
     T <min> <state> <LEFT> <RIGHT> <budget>
                                         run until the configuration equals the target after at least <min> steps
                                         of this command; answer "ok <steps of this command> <total steps>",
                                         "halt <steps> <total>" (the halting transition is not counted) or
                                         "budget <steps> <total>"
     H <budget>                          run until the machine halts: "halt ..." or "budget ..."
   The run continues from where the last command left it, so a list of T commands checks an orbit in order. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define TAPE (1L << 28)
static unsigned char *tape;
static long pos, lo, hi, ones;
static int st;
static unsigned long long total;
static int W[6][2], MV[6][2], NX[6][2], NS = 0;

static void parse(const char *m) {
    int s = 0;
    while (*m) {
        for (int b = 0; b < 2; b++) {
            if (m[0] == '-') NX[s][b] = -1;
            else { W[s][b] = m[0] - '0'; MV[s][b] = m[1] == 'R' ? 1 : -1; NX[s][b] = m[2] - 'A'; }
            m += 3;
        }
        s++;
        if (*m == '_') m++;
    }
    NS = s;
}

static char *L, *R, *TL, *TR;

/* 1 if the tape equals the target (state checked by the caller) */
static int same(const char *tl, long nl, const char *tr, long nr, long tones) {
    if (ones != tones) return 0;
    for (long i = 0; i < nr; i++) if (tr[i] == '1' && !tape[pos + i]) return 0;
    for (long i = 0; i < nl; i++) if (tl[i] == '1' && !tape[pos - 1 - i]) return 0;
    return 1;
}

int main(void) {
    size_t cap = 1 << 26;
    char *line = malloc(cap), cmd[8], mach[64], s1[8];
    L = malloc(cap); R = malloc(cap);
    tape = calloc(TAPE, 1);
    pos = lo = hi = TAPE / 2;
    while (fgets(line, cap, stdin)) {
        if (line[0] == 'M') { sscanf(line, "%s %s", cmd, mach); parse(mach); }
        else if (line[0] == 'S') {
            sscanf(line, "%s %s %s %s", cmd, s1, L, R);
            memset(tape + lo, 0, hi - lo + 1);
            pos = TAPE / 2; st = s1[0] - 'A'; total = 0; ones = 0;
            long nl = L[0] == '-' ? 0 : strlen(L), nr = R[0] == '-' ? 0 : strlen(R);
            for (long i = 0; i < nl; i++) if (L[i] == '1') { tape[pos - 1 - i] = 1; ones++; }
            for (long i = 0; i < nr; i++) if (R[i] == '1') { tape[pos + i] = 1; ones++; }
            lo = pos - nl - 1; hi = pos + nr + 1;
        } else if (line[0] == 'T' || line[0] == 'H') {
            unsigned long long budget, minst = 0, n = 0;
            long nl = 0, nr = 0, tones = 0, dl = -1, dr = -1; int ts = -1, r0 = 0;
            if (line[0] == 'T') {
                sscanf(line, "%s %llu %s %s %s %llu", cmd, &minst, s1, L, R, &budget);
                ts = s1[0] - 'A';
                nl = L[0] == '-' ? 0 : strlen(L); nr = R[0] == '-' ? 0 : strlen(R);
                for (long i = 0; i < nl; i++) if (L[i] == '1') { tones++; dl = i; }
                for (long i = 0; i < nr; i++) if (R[i] == '1') { tones++; dr = i; }
                r0 = nr > 0 && R[0] == '1';
            } else sscanf(line, "%s %llu", cmd, &budget);
            const char *ans = "budget";
            for (;;) {
                if (st == ts && tape[pos] == r0 && ones == tones && n >= minst
                    && (dl < 0 || tape[pos - 1 - dl]) && (dr < 0 || tape[pos + dr])
                    && same(L, nl, R, nr, tones)) { ans = "ok"; break; }
                int b = tape[pos];
                if (NX[st][b] < 0) { ans = "halt"; break; }
                if (n >= budget) break;
                ones += W[st][b] - b;
                tape[pos] = W[st][b];
                pos += MV[st][b];
                st = NX[st][b];
                if (pos < lo) lo = pos; else if (pos > hi) hi = pos;
                if (pos < 8 || pos > TAPE - 8) { ans = "tape"; break; }
                n++;
            }
            total += n;
            printf("%s %llu %llu\n", ans, n, total);
            fflush(stdout);
        }
    }
    return 0;
}
