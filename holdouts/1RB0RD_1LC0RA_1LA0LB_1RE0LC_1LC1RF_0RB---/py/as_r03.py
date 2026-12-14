"""python3 as_r03.py [lockstep|events V N]

The trio 1RB0RD_1LC0RA_1LA0LB_1RE0LC_{1LC,1LD,1RA}1RF_0RB--- is the R03 cursor-core table started in state C, mirrored:
with our states A, B, C renamed C, A, B and left and right exchanged, 1LC / 1LD / 1RA become
1RB0LC_1RC0RA_1LA0LD_1LE0RB_{1RB,1RD,1LC}1LF_0LA--- (37843 and its two E0 relatives), started in C instead of A.

lockstep: runs each pair 3*10^5 steps side by side and checks state, mirrored position and every cell read.
events V N (V = LC, LD or RA): prints the R03 event tapes (state A at the left end, in R03's coordinates) of the
first N steps in the notation of holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md: n is a run (01)^n, | the
separator 00110, other cells in quotes."""
import sys

OURS = {'LC': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---', 'LD': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---',
        'RA': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---'}
R03 = {'LC': '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---', 'LD': '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---',
       'RA': '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---'}
REN = [2, 0, 1, 3, 4, 5]   # our state -> R03 state


def parse(m):
    return [[None if g[3 * r] == '-' else (int(g[3 * r]), 1 if g[3 * r + 1] == 'R' else -1, ord(g[3 * r + 2]) - 65)
             for r in range(2)] for g in m.split('_')]


def lockstep(n=300000):
    for v in OURS:
        A, B = parse(OURS[v]), parse(R03[v])
        ta, tb, pa, pb, sa, sb, ok = {}, {}, 0, 0, 0, 2, True
        for _ in range(n):
            ra, rb = ta.get(pa, 0), tb.get(pb, 0)
            if ra != rb or REN[sa] != sb or pa != -pb:
                ok = False
                break
            x, y = A[sa][ra], B[sb][rb]
            ta[pa], pa, sa = x[0], pa + x[1], x[2]
            tb[pb], pb, sb = y[0], pb + y[1], y[2]
        print(OURS[v], '=', R03[v], 'from C, mirrored:', 'same for' if ok else 'DIFFER before', n, 'steps')


def notation(s):
    out, i = [], 0
    while i < len(s):
        j = i
        while s.startswith('01', j):
            j += 2
        if j > i:
            out.append(str((j - i) // 2)); i = j
        elif s.startswith('00110', i):
            out.append('|'); i += 5
        else:
            if out and out[-1].startswith('"'):
                out[-1] = out[-1][:-1] + s[i] + '"'
            else:
                out.append('"' + s[i] + '"')
            i += 1
    return ' '.join(out)


def events(v, n):
    T = parse(R03[v]); tape = {}; p = lo = hi = 0; st = 2
    for i in range(n):
        if st == 0 and p <= lo:
            print(i, notation(''.join(str(tape.get(x, 0)) for x in range(lo, hi + 1)).rstrip('0')))
        tr = T[st][tape.get(p, 0)]
        if tr is None:
            print('halt', i); return
        tape[p] = tr[0]; p += tr[1]; st = tr[2]; lo = min(lo, p); hi = max(hi, p)


if __name__ == '__main__':
    if sys.argv[1:2] == ['events']:
        events(sys.argv[2], int(float(sys.argv[3])))
    else:
        lockstep()
