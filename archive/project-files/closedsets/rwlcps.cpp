// rwlcps.cpp: Repeated-Word-List n-gram CPS with counts mod m ("closed sets when one stack settles").
// Tape: head between blocks of LEN cells. Each side is a list of runs (word, count) read from the head outward,
// ending in END (blank forever). Counts: exact 1..T-1, or ">=T and == r mod M" (encoded T+r).
// Only the K nearest items of each side are kept; farther items are reconstructed from recorded K-grams
// (every K consecutive items that ever slid out of a window), as in NGramCPS.
// A run whose words are all crossed in the same state and direction is crossed in one macro step (keeps n mod M).
// usage: rwlcps MACHINE LEN T M KL KR [MAXCONF]   -> NONHALT | UNKNOWN | LIMIT
extern "C" {
#include "tm.h"
}
#include <vector>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <map>
#include <deque>
#include <cstring>
using namespace std;
typedef unsigned long long u64;
static tm_machine MC; static int LEN, T, MOD, K[2];
struct Res { int kind; int q; u64 w; };
struct PH { size_t operator()(const pair<u64,int>&p) const { return p.first*1000003ULL ^ p.second; } };
static unordered_map<pair<u64,int>, Res, PH> memo2;
static Res blockAt(int q, u64 w, int pos);
static Res block(int q, u64 w, int fromLeft) {
    pair<u64,int> key{w, (q << 1) | fromLeft};
    auto it = memo2.find(key); if (it != memo2.end()) return it->second;
    int pos = fromLeft ? 0 : LEN - 1; long long lim = (long long)MC.n * LEN * (1LL << LEN) + 5, k = 0; Res r;
    while (1) {
        if (pos < 0) { r = {1, q, w}; break; }
        if (pos >= LEN) { r = {0, q, w}; break; }
        if (++k > lim) { r = {3, 0, 0}; break; }
        int y = (w >> pos) & 1, s = MC.s[q][y];
        if (s < 0) { r = {2, 0, 0}; break; }
        if (MC.w[q][y]) w |= 1ULL << pos; else w &= ~(1ULL << pos);
        pos += MC.d[q][y]; q = s;
    }
    memo2[key] = r; return r;
}
// counts
static int absn(long long n) { return n < T ? (int)n : T + (int)(n % MOD); }
static int cadd(int a, int b) {
    if (a < T && b < T) return absn(a + b);
    long long ra = a < T ? a : a - T, rb = b < T ? b : b - T; // residues (exact values are their own residue mod M)
    return T + (int)((ra + rb) % MOD);
}
static void cdec(int c, vector<int> &out) { // possible values of c-1 (c>=2)
    if (c < T) { out.push_back(c - 1); return; }
    int r = c - T; out.push_back(T + (r + MOD - 1) % MOD);
    if (r == T % MOD) out.push_back(T - 1);
}
struct Item { u64 w; int c; }; // c == 0: END
typedef vector<Item> Side; // [0] = nearest
struct Cfg { int q, dir; Side S[2]; }; // S[0] left, S[1] right; dir 1: facing right (pop from S[1])
static void serside(string &s, const Side &v) { for (auto &it : v) { s.append((const char*)&it.w, 8); s.append((const char*)&it.c, 4); } s.push_back('|'); }
static string ser(const Cfg &c) { string s; s.push_back((char)c.q); s.push_back((char)c.dir); serside(s, c.S[0]); serside(s, c.S[1]); return s; }
static string serv(const Item *a, int n) { string s; for (int i = 0; i < n; i++) { s.append((const char*)&a[i].w, 8); s.append((const char*)&a[i].c, 4); } return s; }
static unordered_set<string> grams[2];
static unordered_map<string, vector<Item>> byPrefix[2];        // prefix (K-1 items) -> far items of grams
static unordered_map<string,int> seenIdx; static vector<int> parent; static int curIdx=-1;
static unordered_set<string> seen; static vector<Cfg> all; static deque<Cfg> work; static long long maxc;
static bool limit = false, newGram = false;
static void addcfg(const Cfg &c) {
    if (c.S[0].size() > (size_t)K[0] || c.S[1].size() > (size_t)K[1]) { fprintf(stderr, "bug size\n"); exit(9); }
    string k = ser(c);
    if (seen.insert(k).second) { seenIdx[k]=(int)all.size(); parent.push_back(curIdx); work.push_back(c); all.push_back(c); if ((long long)seen.size() > maxc) limit = true; }
}
static void recordGram(int side, const Item *a) {
    int k = K[side]; string g = serv(a, k);
    if (!grams[side].insert(g).second) return;
    byPrefix[side][serv(a, k - 1)].push_back(a[k - 1]); newGram = true;
}
static bool needsExt(const Side &v, int side) { return (int)v.size() < K[side] && (v.empty() || v.back().c != 0); }
static void expand(const Side &v, int side, vector<Side> &out) { // windows that may follow v (v has K-1 items if it needs one)
    if (!needsExt(v, side)) { out.push_back(v); return; }
    if ((int)v.size() != K[side] - 1) { fprintf(stderr, "bug ext\n"); exit(9); }
    auto it = byPrefix[side].find(serv(v.data(), (int)v.size()));
    if (it == byPrefix[side].end()) return;
    for (auto &f : it->second) { Side d = v; d.push_back(f); out.push_back(d); }
}
static void push(Side &v, int side, u64 w, int c) {
    if (!v.empty() && v[0].c == 0 && w == 0) return; // blank onto the blank end
    if (!v.empty() && v[0].c != 0 && v[0].w == w) { v[0].c = cadd(v[0].c, c); return; }
    v.insert(v.begin(), Item{w, c});
    if ((int)v.size() > K[side]) { recordGram(side, v.data() + 1); v.pop_back(); }
}
static int stepcfg(const Cfg &c) { // returns 1 on halt
    int f = c.dir, o = 1 - c.dir;
    Item top = c.S[f][0];
    u64 w = top.c == 0 ? 0 : top.w;
    Res r = block(c.q, w, c.dir);
    if (r.kind == 2) return 1;
    if (r.kind == 3) return 0;
    int exitdir = r.kind == 0 ? 1 : 0;
    vector<Side> rests;
    bool whole = top.c != 0 && top.c != 1 && exitdir == c.dir && r.q == c.q;
    if (top.c == 0) rests.push_back(c.S[f]);
    else if (top.c == 1 || whole) { Side s = c.S[f]; s.erase(s.begin()); rests.push_back(s); }
    else { vector<int> ds; cdec(top.c, ds); for (int d : ds) { Side s = c.S[f]; s[0].c = d; rests.push_back(s); } }
    for (auto &rest0 : rests) {
        vector<Side> ex; expand(rest0, f, ex);
        for (auto &rest : ex) {
            Cfg n; n.q = r.q; n.S[f] = rest; n.S[o] = c.S[o];
            int cnt = whole ? top.c : 1;
            if (exitdir == 1) { push(n.S[0], 0, r.w, cnt); n.dir = 1; } else { push(n.S[1], 1, r.w, cnt); n.dir = 0; }
            addcfg(n);
        }
    }
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 7 || tm_parse(argv[1], &MC)) { fprintf(stderr, "usage: rwlcps MACHINE LEN T M KL KR [MAXCONF]\n"); return 1; }
    LEN = atoi(argv[2]); T = atoi(argv[3]); MOD = atoi(argv[4]); K[0] = atoi(argv[5]); K[1] = atoi(argv[6]);
    maxc = argc > 7 ? atoll(argv[7]) : 2000000;
    if (K[0] < 2 || K[1] < 2 || T < 2 || MOD < 1 || LEN > 30) return 1;
    Cfg c0; c0.q = 0; c0.dir = 1; c0.S[0] = {Item{0, 0}}; c0.S[1] = {Item{0, 0}};
    int OFF = getenv("OFF") ? atoi(getenv("OFF")) : 0;
    if (OFF) { Res r = blockAt(0, 0, OFF); if (r.kind == 2) { printf("UNKNOWN start\n"); return 0; } if (r.kind == 3) { printf("NONHALT startloop\n"); return 0; }
        c0.q = r.q; if (r.kind == 0) { c0.dir = 1; if (r.w) c0.S[0] = {Item{r.w, 1}, Item{0, 0}}; } else { c0.dir = 0; if (r.w) c0.S[1] = {Item{r.w, 1}, Item{0, 0}}; } }
    addcfg(c0);
    while (1) {
        newGram = false;
        while (!work.empty() && !limit) {
            Cfg c = work.front(); work.pop_front();
            curIdx = seenIdx[ser(c)];
            if (stepcfg(c)) {
                if (getenv("TRACE")) { vector<int> ch; for (int i=curIdx;i>=0;i=parent[i]) ch.push_back(i);
                  for (int j=(int)ch.size()-1;j>=0;j--) { Cfg &d=all[ch[j]]; fprintf(stderr,"%c%s L:", 'A'+d.q, d.dir?">":"<"); for (int x=(int)d.S[0].size()-1;x>=0;x--) { auto&it=d.S[0][x]; if(it.c==0) fprintf(stderr," $"); else if (it.c<T) fprintf(stderr," %llx^%d", it.w, it.c); else fprintf(stderr," %llx^{%d+%%%d}", it.w, T, it.c-T);} fprintf(stderr," | R:"); for (auto&it:d.S[1]) { if(it.c==0) fprintf(stderr," $"); else if (it.c<T) fprintf(stderr," %llx^%d", it.w, it.c); else fprintf(stderr," %llx^{%d+%%%d}", it.w, T, it.c-T);} fprintf(stderr,"\n"); } } printf("UNKNOWN configs %zu grams %zu %zu\n", seen.size(), grams[0].size(), grams[1].size()); return 0; }
        }
        if (limit || !newGram) break;
        for (auto &c : all) work.push_back(c);
    }
    if (limit) { printf("LIMIT configs %zu\n", seen.size()); return 0; }
    printf("NONHALT configs %zu grams %zu %zu\n", seen.size(), grams[0].size(), grams[1].size()); return 0;
}

static Res blockAt(int q, u64 w, int pos) {
    long long lim = (long long)MC.n * LEN * (1LL << LEN) + 5, k = 0;
    while (1) {
        if (pos < 0) return {1, q, w};
        if (pos >= LEN) return {0, q, w};
        if (++k > lim) return {3, 0, 0};
        int y = (w >> pos) & 1, s = MC.s[q][y];
        if (s < 0) return {2, 0, 0};
        if (MC.w[q][y]) w |= 1ULL << pos; else w &= ~(1ULL << pos);
        pos += MC.d[q][y]; q = s;
    }
}
