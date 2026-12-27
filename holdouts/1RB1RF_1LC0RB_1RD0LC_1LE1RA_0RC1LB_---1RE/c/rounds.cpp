// Exact round program of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE (laws: py/roundmodel/laws.txt), run far.
//
// The word between two returns to the left end is a list of letters: D = 1110, o = 01110, 0 = 000, 1 = 010, the
// fragments [0], [01], [0110] and one end word [01], [001], [011], [0111].  A round is one port call P on it; V is a
// plain call.  Letters on the left stop changing.  For a stretch s of them the program runs the laws on s followed by
// an opaque rest X; when s comes back unchanged with V^a, P, V^b passed on to X, that holds for every X, so from then
// on each round starts behind s with V^a, P, V^b.  Everything is exact; an unknown case stops the program.
//
//   g++ -O2 -o rounds rounds.cpp -lgmpxx -lgmp && ./rounds ROUNDS [EVERY] [dump]
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
enum { D, O, Z, I, F0, F01, F0110, E01, E001, E011, E0111, X };
static const char *CELLS[] = {"1110", "01110", "000", "010", "0", "01", "0110", "01", "001", "011", "0111", "X"};
struct Fail {};
struct Stop { string why; };
struct Op { bool port; mpz_class k; };
struct Word {
    vector<unsigned char> L;
    vector<int> nx, fr;
    vector<Op> out;  // what reached X
    int mk(int l, int n) {
        int i;
        if (!fr.empty()) { i = fr.back(); fr.pop_back(); L[i] = l; nx[i] = n; }
        else { i = L.size(); L.push_back(l); nx.push_back(n); }
        return i;
    }
    void ins(int p, int l) { nx[p] = mk(l, nx[p]); }
    void del(int p) { int q = nx[p]; nx[p] = nx[q]; fr.push_back(q); }
    bool endw(int p) { return L[p] >= E01 && L[p] <= E0111; }
    void V(mpz_class k, int p) {
        while (k > 0) {
            int q = nx[p];
            if (L[p] == F0 && (L[q] == Z || L[q] == I)) at(nx[q]);
            switch (L[p]) {
            case D: k *= 2; p = q; break;
            case O: p = q; break;
            case Z: case I:
                if (L[p] == I) k += 1;
                L[p] = mpz_odd_p(k.get_mpz_t()) ? I : Z;
                k >>= 1; p = q; break;
            case F0110: L[p] = D; break;
            case F0:
                switch (L[q]) {
                case O: L[p] = F01; L[q] = D; k -= 1; break;
                case I: L[p] = F0110; del(p); k -= 1; break;
                case Z: L[p] = I; L[q] = F0; k -= 1; break;
                case D: L[p] = O; del(p); break;  // the call goes on to the rest, as on o
                case E01: L[p] = E011; del(p); k -= 1; endport++; break;
                case X: throw Fail();
                default: throw Stop{string("V on [0] ") + CELLS[L[q]]};
                }
                break;
            case F01:
                if (L[q] == X) throw Fail();
                if (L[q] != D) throw Stop{string("V on [01] ") + CELLS[L[q]]};
                L[p] = Z; del(p); V(1, nx[p]); P(nx[p]); k -= 1; break;
            case E01: L[p] = Z; ins(p, E01); k -= 1; break;
            case E001: L[p] = E011; k -= 1; break;
            case E011: L[p] = D; ins(p, E01); ins(p, Z); k -= 1; break;
            case E0111: L[p] = O; ins(p, E01); k -= 1; break;
            case X: put(false, k); return;
            }
        }
    }
    long endport = 0, B0 = 0, deep = -1, near = 1 << 30;  // deepest port event inside the end digits, per round
    void at(int p) {  // p: first letter after the ones a port event just used
        long n = 0;
        while (L[p] == Z || L[p] == I) n++, p = nx[p];
        if (!endw(p)) return;
        if (B0 - n > deep) deep = B0 - n;
        if (n < near) near = n;
    }
    void put(bool port, const mpz_class &k) {
        if (!port && !out.empty() && !out.back().port) out.back().k += k;
        else out.push_back({port, k});
    }
    void P(int p) {
        vector<int> after;
        for (bool go = true; go;) {
            int q = nx[p];
            if (L[p] == Z || L[p] == I) at(q);
            switch (L[p]) {
            case D: V(1, q); after.push_back(q); p = q; break;
            case O: after.push_back(q); p = q; break;
            case Z: L[p] = F0; ins(p, O); go = false; break;
            case I:
                switch (L[q]) {
                case I: L[p] = O; L[q] = D; V(2, nx[q]); go = false; break;
                case D: L[p] = O; L[q] = O; V(2, nx[q]); go = false; break;
                case O: L[p] = O; L[q] = Z; V(1, nx[q]); p = nx[q]; break;
                case E01: L[p] = O; L[q] = E01; ins(p, Z); ins(p, D); go = false; endport++; break;
                case Z: {
                    int r = nx[q];
                    L[p] = O;
                    switch (L[r]) {
                    case Z: L[r] = I; ins(r, F0); break;
                    case O: L[r] = F01; ins(r, D); break;
                    case I: L[r] = F0110; break;
                    case D: L[r] = O; V(1, nx[r]); break;
                    case E011: L[r] = E0111; endport++; break;
                    case E01: L[r] = E011; endport++; break;
                    case X: throw Fail();
                    default: throw Stop{string("P on 1 0 ") + CELLS[L[r]]};
                    }
                    go = false; break;
                }
                case X: throw Fail();
                default: throw Stop{string("P on 1 ") + CELLS[L[q]]};
                }
                break;
            case X: put(true, 0); go = false; break;
            default: throw Stop{string("P on ") + CELLS[L[p]]};
            }
        }
        for (size_t i = after.size(); i--;) V(1, after[i]);
    }
};
int main(int argc, char **argv) {
    long N = argc > 1 ? atol(argv[1]) : 1000, every = argc > 2 ? atol(argv[2]) : N;
    bool dump = argc > 3;
    Word w;
    int h = w.mk(E01, -1);
    h = w.mk(Z, h); h = w.mk(D, h);  // after 53 steps: 1110 | 1110 000 01
    string pre;
    long prelen = 0, minB = 1 << 30, lastend = 0;
    mpz_class a = 0, b = 0;
    vector<long> hist;
    try {
        for (long r = 1; r <= N; r++) {
            long e0 = w.endport;
            w.deep = -1;
            w.V(a, h); w.P(h); w.V(b, h);
            if (w.endport != e0) lastend = r;
            long n = 0, B = 0;
            for (int p = h; p >= 0; p = w.nx[p]) {
                n++;
                if (w.L[p] == Z || w.L[p] == I) B++;
                else if (!w.endw(p)) B = 0;
            }
            if (B < minB) minB = B;
            w.B0 = B;
            if (r > 200) { size_t d = w.deep < 0 ? 0 : w.deep; if (d >= hist.size()) hist.resize(d + 1); hist[d]++; }
            if (dump) {
                printf("%s", pre.c_str());
                for (int p = h; p >= 0; p = w.nx[p]) printf("%s", CELLS[w.L[p]]);
                puts("");
            }
            if (r % every == 0) {
                printf("round %ld: %ld letters, %ld fixed, %ld digits at the right end, "
                           "at least %ld since the last line; last port at the end word: round %ld\n",
                           r, prelen + n, prelen, B, minB, lastend);
                fflush(stdout);
                minB = 1 << 30;
            }
            if (r % 100 == 0) {
                for (long m = (n - B) * 9 / 10; m > 20; m = m * 7 / 8) {
                    Word t;
                    vector<int> l;
                    int p = h;
                    for (long i = 0; i < m; i++, p = w.nx[p]) l.push_back(w.L[p]);
                    int th = t.mk(X, -1);
                    for (long i = m; i--;) th = t.mk(l[i], th);
                    try { t.V(a, th); t.P(th); t.V(b, th); } catch (Fail &) { continue; }
                    long i = 0;
                    int s = th;
                    while (i < m && t.L[s] == l[i]) s = t.nx[s], i++;
                    if (i < m || t.L[s] != X) continue;
                    mpz_class na = 0, nb = 0;
                    int ports = 0;
                    for (auto &o : t.out) if (o.port) ports++; else (ports ? nb : na) += o.k;
                    if (ports != 1) continue;
                    a = na; b = nb; prelen += m;
                    for (long i = 0; i < m; i++) { if (dump) pre += CELLS[l[i]]; w.fr.push_back(h); h = w.nx[h]; }
                    break;
                }
            }
        }
    } catch (Stop &s) { printf("STOP: %s\n", s.why.c_str()); }
    printf("rounds after 200 by the deepest digit a port event used at the right end:");
    for (size_t i = 0; i < hist.size(); i++) printf(" %zu:%ld", i, hist[i]);
    // every call that enters the letters behind the fixed part takes at least one step
    mpz_class c = a + b;
    printf("\nat least 10^%ld steps\n", (long)((mpz_sizeinbase(c.get_mpz_t(), 2) - 1) * 0.30102999566));
}
