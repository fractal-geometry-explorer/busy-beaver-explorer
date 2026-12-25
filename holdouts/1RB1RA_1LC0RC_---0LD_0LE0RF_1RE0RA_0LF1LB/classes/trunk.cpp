// trunk A B: follows the run from blank tape through the sizes [A, B) of its single tapes D [] [0 0 n] (one solid block).
// Start: all sizes in [A - 20000, A - 19000) are followed until they have merged into one run, the trunk.  The merge
// point m is written out; the part before (ending at A, run with JOIN = m) must pass through m, which joins the parts.
// Checkpoint contract of notes/long-runs.md ($LR_CKPT/state): n, count, digest; result lines in $LR_CKPT/result.
#include "bmap.h"
#include <set>
#include <string>
#include <ctime>
#include <csignal>
static volatile sig_atomic_t stop_ = 0;
static void onterm(int) { stop_ = 1; }
static std::string dir() { const char *d = getenv("LR_CKPT"); return d ? d : "."; }
static void put(const char *name, const char *text) {
    std::string p = dir() + "/" + name, t = p + ".tmp"; FILE *f = fopen(t.c_str(), "w"); fputs(text, f); fflush(f); fclose(f); rename(t.c_str(), p.c_str());
}
int main(int c, char **v) {
    ll A = atoll(v[1]), B = atoll(v[2]), m = 0, n = 0, k = 0, dig = 1469598103934665603LL, join = c > 3 ? atoll(v[3]) : 0, met = 0;
    signal(SIGTERM, onterm); char buf[512];
    FILE *f = fopen((dir() + "/state").c_str(), "r");
    if (f) { if (fscanf(f, "%lld %lld %lld %lld", &m, &n, &k, &dig) != 4) return 2; fclose(f); }
    else {                                                            // merge the window
        std::set<ll> q; for (ll x = A - 20000; x < A - 19000; x++) q.insert(x);
        while (q.size() > 1) { ll x = *q.begin(); q.erase(q.begin()); ll y = fnum(x, 100000000); if (y < 0) { fprintf(stderr, "window start %lld stops: %lld\n", x, y); return 2; } q.insert(y); }
        m = n = *q.begin();
    }
    time_t last = time(0); const char *dl = getenv("LR_DEADLINE"); ll deadline = dl ? atoll(dl) - 90 : 1LL << 62;
    while (n < B || (join && n < join)) {
        ll r = fnum(n, 100000000);
        if (r < 0) { snprintf(buf, sizeof buf, "STOP at single tape %lld (count %lld): %lld\n", n, k, r); put("result", buf); fputs(buf, stdout); return 0; }
        n = r; k++; if (n == join) met = 1; dig = (dig ^ n) * 1099511628211LL;
        if ((k & 0xfffff) == 0) {
            time_t t = time(0);
            if (t - last >= 300 || stop_ || t >= deadline) {
                snprintf(buf, sizeof buf, "%lld %lld %lld %lld\n", m, n, k, dig); put("state", buf);
                snprintf(buf, sizeof buf, "n=%lld of %lld (%.2f%%) count %lld digest %016llx", n, B, 100.0 * (n - A) / (B - A), k, (unsigned long long)dig); put("PROGRESS", buf);
                last = t; if (stop_) return 3;
            }
        }
    }
    snprintf(buf, sizeof buf, "%lld %lld %lld %lld\n", m, n, k, dig); put("state", buf);
    snprintf(buf, sizeof buf, "trunk %lld..%lld: merged at %lld, no stop, %lld single tapes, ended at %lld%s, digest %016llx\n", A, B, m, k, n,
             join ? (met ? ", passed the next part's merge point" : ", MISSED the next part's merge point") : "", (unsigned long long)dig);
    put("result", buf); fputs(buf, stdout); put("PROGRESS", buf); return 0;
}
