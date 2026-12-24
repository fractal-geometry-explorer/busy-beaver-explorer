"""T81 pair: decode the left-end visits logged by gatelog and list the fronts a^n | with n = 1 mod 3; then measure how
often one step makes such a front on random tapes with the runs' block patterns.
usage: g++ -O2 -std=c++17 -w -I<repo>/tools/c -o gatelog gatelog.cpp; gcc -O2 -o oracle oracle.c
       T81_ORACLE=./oracle python3 t81_gate.py ./gatelog [MAX_MACRO]      (about 2 minutes at the default 10^9)"""
import sys, subprocess, random
from t81 import M40, TOK, merge, oracle, fmt
M91 = '1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA'
REN = dict(zip('ABCDEF', 'EABCDF'))     # states of M91 -> states of M40
T = {}
for i, tr in enumerate(M40.split('_')):
    for b in (0, 1):
        s = tr[3*b:3*b+3]
        T['ABCDEF'[i], b] = None if s[0] == '-' else (s[0], 1 if s[1] == 'R' else -1, s[2])

def left_event(q, runs):
    """the head enters the blank from the right in state q: run on until it is at the left edge in state E"""
    pre, rest = [], list(runs)
    while rest and len(pre) < 8:
        sy, c = rest[0]; pre.append(format(sy, '04b'))
        if c > 1: rest[0] = (sy, c-1)
        else: rest.pop(0)
    tape = list('0'*12 + ''.join(pre)); pos = lo = 11
    while not (pos <= lo and q == 'E'):
        w, d, nq = T[q, int(tape[pos])]          # a halt or leaving the window would raise an error
        tape[pos] = w; pos += d; q = nq; lo = min(lo, pos)
        assert 0 <= pos < len(tape)
    return ''.join(tape[pos:]), rest

def tokens(pre, rest):
    out, gap = [], None
    def feed(bits):
        nonlocal gap
        for ch in bits:
            if ch == '1':
                if gap is not None: out.append((TOK.get(gap, f'g{gap}'), 1))
                gap = 0
            elif gap is not None: gap += 1
    feed(pre)
    for sy, c in rest:
        b = format(sy, '04b')
        if c <= 6: feed(b*c); continue
        feed(b*2); n0 = len(out); feed(b); new = out[n0:]
        assert new and len(set(new)) == 1
        out.append((new[0][0], len(new)*(c-3)))
    return merge(out + [('e', 1)])

def gate(C): return len(C) > 1 and C[0][0] == 'a' and C[0][1] % 3 == 1 and C[1][0] == '|'

def visits(prog, m, macro):
    V = []
    for l in subprocess.Popen([prog, m, '4', macro, '100000'], stdout=subprocess.PIPE, text=True).stdout:
        if l[0] == '#': print(m, l.strip()); continue
        h, r = l.split('|'); mac, lg, q = h.split(); r = r.split(); assert r[-1] == 'end'
        runs = [tuple(map(int, z.split(':'))) for z in r[:-1]]
        V.append((float(lg), tokens(*left_event(REN[q] if m == M91 else q, runs))))
    return V

def head(C):            # the tape without its tail (a3 |)^K a2 e
    i = len(C)-2
    while i >= 2 and C[i-1] == ('|', 1) and C[i-2] == ('a', 3): i -= 2
    return C[:i]

if __name__ == '__main__':
    shapes = []
    for m in (M40, M91):
        V = visits(sys.argv[1], m, sys.argv[2] if len(sys.argv) > 2 else '1000000000')
        print(m, len(V), 'visits; halting-type fronts:', [('10^%.2f' % lg, fmt(C)[:60]) for lg, C in V if gate(C)])
        shapes += [head(C) for lg, C in V if lg > 12 and 3 <= len(head(C)) <= 16 and not gate(C)]
    random.seed(1); Y = [('a', 3), ('|', 1)]*4 + [('a', 2), ('e', 1)]
    for N, k in ((12, 6000), (25, 6000), (50, 6000), (100, 6000), (200, 3000), (400, 1500)):
        B = []
        for _ in range(k):
            C = merge([(t, c if c <= 6 else random.randint(1, N)) for t, c in random.choice(shapes)] + Y)
            B.append(merge([(C[0][0], C[0][1]+1)] + list(C[1:])) if gate(C) else C)
        g = sum(z is not None and gate(D) for _, z, D in oracle(B, maxs=1e8))
        print('N', N, 'steps', k, 'halting-type fronts made', g, 'rate*N %.2f' % (g/k*N))
