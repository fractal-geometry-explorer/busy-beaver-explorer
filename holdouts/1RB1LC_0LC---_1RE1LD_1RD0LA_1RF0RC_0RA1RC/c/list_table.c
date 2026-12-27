/* list_table.c: the run of 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC on the list of counters, by rules only.

   The tape at a visit of the left end is  C> 1 (10)^a0 s1 (10)^a1 ... sk (10)^ak  (README, "The list as a binary
   counter").  One trip is one of five rules: drain (lean/Drain.lean), overflow, merge, rebuild, merge-overflow
   (README, "The whole trip table").  list_acc.c runs the raw machine at every trip that is not a drain step; this
   program applies the rules instead and stops at a list no rule covers.  Both start from `1 (10)^4`, the tape at
   step 75, and must print the same END line for the same number of trips.

   usage: list_table TRIPS [NEAR]
   with NEAR, prints every drain step after trip 20000 that empties a counter whose left neighbour holds at most
   NEAR copies.
   output: the list after TRIPS trips in the format of list_acc.c, the count of each rule, and the smallest left
   neighbour of a counter emptied by a drain step after trip 20000 (1 behind a separator 0 would be a halt). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
#define CAP 8192
static int s[CAP], k; static ll a[CAP], a0;
static void ins(int i, int n) { memmove(s + i + n, s + i, (k - i) * sizeof(int)); memmove(a + i + n, a + i, (k - i) * sizeof(ll)); k += n; }
static void del(int i, int n) { memmove(s + i, s + i + n, (k - i - n) * sizeof(int)); memmove(a + i, a + i + n, (k - i - n) * sizeof(ll)); k -= n; }
static void pr(const char *tag, ll n) { printf("%s %lld a0=%lld [", tag, n, a0); for (int i = 0; i < k; i++) printf("%s%d:%lld", i ? " " : "", s[i], a[i]); printf("]\n"); }
static const char *names[] = {"drain", "overflow", "merge", "rebuild", "merge-overflow"};
static ll minprev = -1, trips, near = -1;
static int trip(void) {
    int i = 0, e = -1;
    while (i < k && s[i] == 0) { if (a[i] == 0 && e < 0) e = i; i++; }      /* i: first separator 1, or k */
    if (e < 0) {
        if (i == k) {                                                        /* overflow */
            if (k == 0) { s[0] = 1; a[0] = a0 + 1; k = 1; a0 = 2; return 1; }
            for (int j = 1; j < k; j++) s[j] = 1;
            a[0]--; s[k] = 1; a[k] = 1; k++;
            ins(0, 1); s[0] = 1; a[0] = a0 + 1; a0 = 2; return 1;
        }
        if (a[i] < 1) return -1;
        if (a[i] == 1 && i >= 1 && trips > 20000) {
            if (minprev < 0 || a[i - 1] < minprev) minprev = a[i - 1];
            if (a[i - 1] <= near) {
                printf("NEAR trip %lld: counter %d of %d empties, left neighbour %lld, next ", trips, i + 1, k, a[i - 1]);
                if (i + 1 < k) printf("%d:%lld\n", s[i + 1], a[i + 1]); else printf("none\n");
            }
        }
        for (int j = 0; j < i; j++) s[j] = 1;
        s[i] = 0; a[i]--; a0 += 2; return 0;
    }
    if (e + 1 < k && s[e + 1] == 1) {                                        /* merge */
        if (e == 0) return -1;
        for (int j = 0; j < e - 1; j++) s[j] = 1;
        s[e - 1] = 1; a[e - 1] += a[e + 1]; del(e, 2); a0 += 2; return 2;
    }
    for (int j = e + 1; j < i; j++) if (a[j] == 0) return -1;
    if (i == k) {                                                            /* merge-overflow */
        if (e == 0 || e + 1 >= k) return -1;
        for (int j = 0; j < k; j++) s[j] = 1;
        a[e - 1] += a[e + 1]; del(e, 2); s[k] = 1; a[k] = 1; k++; a0 += 2; return 4;
    }
    if (a[i] < 1) return -1;                                                 /* rebuild */
    for (int j = e + 2; j < i; j++) s[j] = 1;
    s[i] = 0; a[i]--;
    if (e == 0) { s[0] = 0; a[0] = 1; ins(0, 1); s[0] = 1; a[0] = a0; }
    else if (e == 1) {
        if (a[0] < 2) return -1;
        a[0] -= 2; s[1] = 1; a[1] = 2; ins(0, 1); s[0] = 1; a[0] = a0 + 1;
    } else {
        if (a[0] < 1 || a[e - 1] < 2) return -1;
        a[0]--; for (int j = 1; j < e; j++) s[j] = 1;
        a[e - 1]--; s[e] = 1; a[e] = 2; ins(0, 1); s[0] = 1; a[0] = a0 + 1;
    }
    a0 = 2; return 3;
}
int main(int argc, char **argv) {
    ll T = argc > 1 ? (ll)atof(argv[1]) : 1000000, cnt[5] = {0};
    if (argc > 2) near = atoll(argv[2]);
    a0 = 4; k = 0;
    for (trips = 0; trips < T; trips++) {
        if (k + 4 >= CAP) { printf("list too long\n"); break; }
        int r = trip();
        if (r < 0) { pr("NO RULE", trips); break; }
        cnt[r]++;
        while (k > 0 && s[k - 1] == 0 && a[k - 1] == 0) k--;
    }
    pr("END", trips);
    for (int r = 0; r < 5; r++) printf("%s %lld\n", names[r], cnt[r]);
    printf("counters %d; smallest left neighbour of a counter emptied by a drain step after trip 20000: %lld\n", k, minprev);
    return 0;
}
