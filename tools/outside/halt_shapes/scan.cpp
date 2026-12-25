// Closest approaches of a machine's run from blank tape to given halting shapes.
//
// usage: scan TNF STEPS < shapes
//   each input line: STATE(0-5) LEFT HEAD RIGHT, words of 0 and 1 with the cell nearest the head first, "." if empty,
//   at most 60 cells a side.
// Each output line after the first: the shape, then
//   vis   visits of the run in the shape's state on its head cell
//   best  least number of wrong cells at such a visit;  nbest, last: how often, and the last step with that number
//   n1    visits with exactly one wrong cell;  late: those in the second half of the run
//   cul   how often each cell was the one wrong cell (left word first, then right word)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

struct Shape {
    int state, head;
    string left, right;
    u64 lmask = 0, lval = 0, rmask = 0, rval = 0;
    long visits = 0, nbest = 0, last = 0, n1 = 0, late = 0;
    int best = 99;
    vector<long> culprit;
};

static void pack(const string& w, u64& mask, u64& val) {
    for (size_t i = 0; i < w.size(); i++) {
        mask |= 1ull << i;
        if (w[i] == '1') val |= 1ull << i;
    }
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    string t = argv[1];
    const long N = atol(argv[2]);
    int wr[6][2], dir[6][2], nxt[6][2];
    for (int q = 0; q < 6; q++)
        for (int a = 0; a < 2; a++) {
            const char* p = &t[q * 7 + a * 3];
            nxt[q][a] = -1;
            if (p[0] == '-') continue;
            wr[q][a] = p[0] - '0', dir[q][a] = p[1] == 'R' ? 1 : -1, nxt[q][a] = p[2] - 'A';
        }
    vector<Shape> shapes;
    string q, l, h, r;
    while (cin >> q >> l >> h >> r) {
        Shape x;
        x.state = stoi(q), x.head = stoi(h);
        x.left = l == "." ? "" : l, x.right = r == "." ? "" : r;
        if (x.left.size() > 60 || x.right.size() > 60) return 3;
        pack(x.left, x.lmask, x.lval), pack(x.right, x.rmask, x.rval);
        x.culprit.assign(x.left.size() + x.right.size(), 0);
        shapes.push_back(x);
    }
    vector<int> by[6][2];
    for (size_t i = 0; i < shapes.size(); i++) by[shapes[i].state][shapes[i].head].push_back(i);

    // L and R hold the nearest 62 and 63 cells of each side (bit 0 nearest), refreshed from the byte tape at the far end
    u64 L = 0, R = 0;
    const long grow = 1 << 20;
    vector<unsigned char> T(2 * grow + 256, 0);
    long p = grow + 128, k = 0;
    int s = 0;
    for (; k < N; k++) {
        const int a = T[p];
        for (int i : by[s][a]) {
            Shape& x = shapes[i];
            const u64 e = (L ^ x.lval) & x.lmask, f = (R ^ x.rval) & x.rmask;
            const int wrong = __builtin_popcountll(e) + __builtin_popcountll(f);
            x.visits++;
            if (wrong < x.best) x.best = wrong, x.nbest = 0;
            if (wrong == x.best) x.nbest++, x.last = k;
            if (wrong == 1) {
                x.n1++, x.late += k > N / 2;
                x.culprit[e ? __builtin_ctzll(e) : x.left.size() + __builtin_ctzll(f)]++;
            }
        }
        if (nxt[s][a] < 0) {
            printf("HALT ");
            break;
        }
        T[p] = wr[s][a];
        if (dir[s][a] > 0) {
            L = (L << 1) | T[p];
            p++;
            if (p + 66 >= (long)T.size()) T.resize(T.size() + grow, 0);
            R = ((R >> 1) & ~(1ull << 62)) | (u64)T[p + 63] << 62;
        } else {
            R = ((R << 1) | T[p]) & 0x7fffffffffffffffull;
            p--;
            if (p < 100) {
                vector<unsigned char> U(T.size() + grow, 0);
                copy(T.begin(), T.end(), U.begin() + grow);
                T.swap(U), p += grow;
            }
            L = ((L >> 1) & ~(3ull << 62)) | (u64)T[p - 63] << 62;
        }
        s = nxt[s][a];
    }
    printf("steps %ld\n", k);
    for (auto& x : shapes) {
        printf("%d %s %d %s vis=%ld best=%d nbest=%ld last=%ld n1=%ld late=%ld cul=", x.state,
               x.left.empty() ? "." : x.left.c_str(), x.head, x.right.empty() ? "." : x.right.c_str(), x.visits, x.best,
               x.nbest, x.last, x.n1, x.late);
        for (size_t i = 0; i < x.culprit.size(); i++) printf("%s%ld", i ? "," : "", x.culprit[i]);
        puts("");
    }
}
