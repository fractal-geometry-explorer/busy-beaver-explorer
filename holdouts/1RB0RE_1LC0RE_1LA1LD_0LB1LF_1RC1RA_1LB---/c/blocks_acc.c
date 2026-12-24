/* blocks_acc.c: the run of 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- on the list of blocks, one trip per step.

   At a visit of the right end the tape is  s1 (01)^n1 s2 (01)^n2 ... sk (01)^nk 0011 B>  with separators si of one
   cell (the first one is 1 with blank tape on its left).  One trip applies one of eight rules (README, "The whole
   trip table"); py/trip_table.py checks the same table against the raw machine.  This program applies the table
   TRIPS times from the list after the machine's second visit, `1 (01)^5 0 (01)^2`, and stops if no rule applies.

   usage: blocks_acc TRIPS [REPORT_EVERY [v]]
   With a third argument, every rebuild prints the block two places left of the stop block (separator:copies); a
   halt needs that block to be empty or nearly so (README, "No invariant, but one event to watch").
   output: counts of each rule, the smallest block a drain took from (after the first 1000 trips), the list at the end. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP 4096
static int sep[CAP]; static long long n[CAP]; static int k; /* items 0..k-1 */
static const char *names[] = {"drain", "drain2", "drain-odd1", "overflow", "rebuild-left", "rebuild", "unwall", "merge"};
static void del(int i) { memmove(sep + i, sep + i + 1, (k - i - 1) * sizeof(int)); memmove(n + i, n + i + 1, (k - i - 1) * sizeof(long long)); k--; }
static void norm(void) {
    while (k && sep[0] == 0 && n[0] == 0) del(0);
    if (k && sep[0] == 0) { sep[0] = 1; n[0]--; }
}
static void show(void) { for (int i = 0; i < k; i++) printf("%d:%lld ", sep[i], n[i]); printf("\n"); }
static long long minfrom = -1; static long long trips; static int verbose;
static void took(long long left) { if (trips > 1000 && (minfrom < 0 || left < minfrom)) minfrom = left; }
static int trip(void) {
    int i = k - 1, last = k - 1;
    for (;; i--) {
        if (n[i] % 2 == 0) break;
        if (sep[i] == 1) {
            if (i > 0) {
                if (n[i - 1] < 1) return -1;
                took(n[i - 1]); n[i - 1]--; sep[i] = 0; n[last] += 3; norm(); return 2;
            }
            n[0] += 2; for (int m = 1; m < k; m++) sep[m] = 1; sep[k] = 0; n[k] = 2; k++; return 3;
        }
    }
    if (i == 0) {
        n[0]++; for (int m = 1; m < k; m++) sep[m] = 1;
        memmove(sep + 1, sep, k * sizeof(int)); memmove(n + 1, n, k * sizeof(long long));
        sep[0] = 1; n[0] = 1; k++; sep[k] = 0; n[k] = 2; k++; return 4;
    }
    if (sep[i] == 0) {
        if (n[i - 1] >= 1) { took(n[i - 1]); n[i - 1]--; n[last] += 3; return 0; }
        if (sep[i - 1] == 1) {          /* `1 0` in front of the even block: both cells go */
            n[last] += 3;
            if (i - 1 == 0) del(0); else { n[i - 2] += n[i]; del(i - 1); del(i - 1); }
            norm(); return 6;
        }
        if (verbose) { printf("REBUILD trip %lld at block %d of %d: second neighbour ", trips, i + 1, k); if (i >= 2) printf("%d:%lld\n", sep[i - 2], n[i - 2]); else printf("none (left end)\n"); }
        sep[i] = 1; n[i]++; for (int m = i + 1; m < k; m++) sep[m] = 1;
        del(i - 1); sep[k] = 0; n[k] = 2; k++; return 5;
    }
    if (n[i - 1] >= 2) { took(n[i - 1]); n[i - 1] -= 2; sep[i] = 0; n[i]++; n[last] += 3; return 1; }
    if (n[i - 1] == 1 && sep[i - 1] == 1) {
        n[last] += 3;
        if (i - 1 == 0) del(0);
        else { n[i - 2] += 1 + n[i]; del(i - 1); del(i - 1); }
        return 7;
    }
    return -1;
}
int main(int argc, char **argv) {
    long long T = argc > 1 ? (long long)atof(argv[1]) : 1000000, every = argc > 2 ? (long long)atof(argv[2]) : 0, cnt[8] = {0};
    verbose = argc > 3;
    sep[0] = 1; n[0] = 5; sep[1] = 0; n[1] = 2; k = 2;
    int maxk = 2;
    for (trips = 0; trips < T; trips++) {
        if (k + 2 >= CAP) { printf("list too long\n"); break; }
        int r = trip();
        if (r < 0) { printf("NO RULE at trip %lld: ", trips); show(); break; }
        cnt[r]++; if (k > maxk) maxk = k;
        if (every && (trips + 1) % every == 0) { printf("trip %lld: %d blocks: ", trips + 1, k); show(); fflush(stdout); }
    }
    printf("trips %lld\n", trips);
    for (int r = 0; r < 8; r++) printf("%s %lld\n", names[r], cnt[r]);
    printf("blocks %d (most %d); smallest block a drain took from after trip 1000: %lld\nlist: ", k, maxk, minfrom); show();
    return 0;
}
