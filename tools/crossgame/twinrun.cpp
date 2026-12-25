// twinrun START SECONDS OUT [k a b]: fast run of the twin sweepers' table (1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA) on a
// run-length tape of 20-cell blocks, with the block behind the head carried along so that sweeps are single moves.
// START is the start state (A: that machine, D: its twin, mirrored).  With k a b the tape is not blank but
//   L^k 1011 (1011101100)^a 1011101110110010110 (1011)^b 10,   L = 10111011010111011101100, head on the first cell.
// One line per turn at the left edge: step, state, cells of the 23-lattice from the 46th cell on, then cells and ones behind
// the lattice, number of runs of at least 4 blocks, and those runs when there are at most 3.
// With AT=step in the environment it writes the whole tape at the first such turn from that step on instead.
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <vector>
#include <unordered_map>
using namespace std; typedef long long ll; typedef unsigned long long ull; typedef unsigned __int128 u128;
const int K = 20, M = 1 << K;
const char *TABLE = "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA";
int nxt[12], wr[12], mv[12];
struct Move { int emit, back; short q, d; ll steps; };   // d = 0: halt
struct Run { int s; ll n; };
unordered_map<ull, Move> memo;
vector<Run> S[2];                                         // blocks left (0) and right (1) of the head, nearest last

// head enters block `ahead` in direction d with block `back` behind it; run until it leaves the 40 cells
Move &blockmove(int q, int d, int back, int ahead) {
    ull key = ((ull)back << K | ahead) * 12 + q * 2 + (d > 0);
    auto it = memo.find(key); if (it != memo.end()) return it->second;
    ull c = d > 0 ? (ull)back << K | ahead : (ull)ahead << K | back;
    int p = d > 0 ? K : K - 1; Move r{0, 0, 0, 0, 0};
    while (p >= 0 && p < 2 * K) {
        int b = c >> (2 * K - 1 - p) & 1, i = q * 2 + b; r.steps++;
        if (nxt[i] < 0) return memo[key] = r;
        if (wr[i] != b) c ^= 1ull << (2 * K - 1 - p);
        p += mv[i]; q = nxt[i];
        if (r.steps > 1000000000) { puts("loop inside 40 cells"); exit(1); }
    }
    r.q = q; r.d = p < 0 ? -1 : 1; r.emit = r.d > 0 ? c >> K : c & (M - 1); r.back = r.d > 0 ? c & (M - 1) : c >> K;
    return memo[key] = r;
}
void push(vector<Run> &v, int s, ll n) {
    if (!v.empty() && v.back().s == s) v.back().n += n; else if (!(v.empty() && s == 0)) v.push_back({s, n});
}
string bits(int s) { string y; for (int j = K - 1; j >= 0; j--) y += char('0' + (s >> j & 1)); return y; }

int main(int c, char **v) {
    for (int i = 0; i < 12; i++) {
        const char *p = TABLE + i / 2 * 7 + i % 2 * 3;
        if (p[0] == '-') nxt[i] = -1; else { wr[i] = p[0] - '0'; mv[i] = p[1] == 'R' ? 1 : -1; nxt[i] = p[2] - 'A'; }
    }
    int q = v[1][0] - 'A', d = 1, bk = 0; double limit = atof(v[2]); FILE *o = fopen(v[3], "w");
    if (c > 6) {
        string t; for (int k = atoi(v[4]); k--;) t += "10111011010111011101100";
        t += "1011"; for (ll a = atoll(v[5]); a--;) t += "1011101100";
        t += "1011101110110010110"; for (ll b = atoll(v[6]); b--;) t += "1011";
        t += "10"; while (t.size() % K) t += '0';
        for (ll i = (ll)t.size() / K - 1; i >= 0; i--) push(S[1], stoi(t.substr(i * K, K), 0, 2), 1);
    }
    const char *at = getenv("AT"); u128 step = 0; ll visits = 0, moves = 0; bool halt = false;
    while (true) {
        auto &A = S[d > 0], &B = S[d < 0];
        Move t = blockmove(q, d, bk, A.empty() ? 0 : A.back().s); moves++;
        if (!t.d) { step += t.steps; halt = true; break; }
        bool turn = t.d != d;
        if (t.q == q && !turn && t.back == bk && !A.empty()) {        // the same move for every block of the run
            ll n = A.back().n; step += (u128)n * t.steps; A.pop_back(); push(B, t.emit, n);
        } else {
            step += t.steps; if (!A.empty() && --A.back().n == 0) A.pop_back();
            push(S[t.d < 0], t.emit, 1); q = t.q; d = t.d; bk = t.back;
        }
        if (turn && d == 1 && (S[0].empty() || (S[0].size() == 1 && S[0][0].n == 1))) {
            visits++; vector<Run> Z = S[1]; Z.push_back({bk, 1}); if (!S[0].empty()) Z.push_back(S[0][0]);
            if (at && step >= (u128)atoll(at)) {
                for (ll i = Z.size() - 1; i >= 0; i--) for (ll n = Z[i].n; n--;) fputs(bits(Z[i].s).c_str(), o);
                printf("step %lld state %c\n", (ll)step, 'A' + q); return 0;
            }
            if (at) continue;
            string x; ll cells = 0, ones = 0, big = 0; bool open = true;
            for (ll i = Z.size() - 1; i >= 0; i--) {                  // write out the blocks up to the first long run
                ll n = Z[i].n; big += n >= 4;
                if (open) for (int r = 0; r < 4 && n; r++, n--) x += bits(Z[i].s);
                if (Z[i].n >= 4) open = false;
                cells += n * K; ones += n * __builtin_popcount(Z[i].s);
            }
            size_t p0 = x.find('1'); if (p0 == string::npos || p0 + 68 >= x.size()) continue;
            size_t p = p0 += 45; while (p + 23 < x.size() && x[p] == x[p + 23]) p++;
            p += 23; if (p < x.size()) cells += x.size() - p;
            for (size_t j = p; j < x.size(); j++) ones += x[j] == '1';
            fprintf(o, "%.0Lf %c %zu %lld %lld %lld", (long double)step, 'A' + q, p - p0, cells, ones, big);
            if (big <= 3) for (ll i = Z.size() - 1; i >= 0; i--) if (Z[i].n >= 4) fprintf(o, " %s^%lld", bits(Z[i].s).c_str(), Z[i].n);
            fputc('\n', o);
        }
        if (!(moves & 0xfffff) && clock() / (double)CLOCKS_PER_SEC > limit) break;
    }
    printf("%s %s steps %.4Lg moves %lld edge turns %lld\n", v[1], halt ? "HALT" : "no halt", (long double)step, moves, visits);
}
