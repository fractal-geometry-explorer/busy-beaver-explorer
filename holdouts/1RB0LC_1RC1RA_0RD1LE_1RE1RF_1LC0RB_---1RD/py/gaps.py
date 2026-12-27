#!/usr/bin/env python3
"""Gaps between breaks: does the distance measured in visits ever shrink?

  gaps.py real      the measure on the gaps of the machine's own tapes (1 min)
  gaps.py patterns  repeating gaps that a break copies while the measure shrinks (1 s)
  gaps.py random N  one gap of the tape filled with random bits, N times each (4 min for N = 100)

A break reads the bits of the gap on its right and gives bits to the gap on its left (`mv`, the moves of
lean/FarBreaks.lean). It needs a number of visits for this and lets the head through (a pass) at some of them.
A gap x is read by break A, which passes p times and writes y; the next break B needs v visits to read y.
The measure of the stretch is v - p: if it stays above a constant, B never catches up with A over this data.
"""
import os, random, subprocess, sys, tempfile
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))


def mv(s):
    """One move of a break in state (mode, m, bits read ahead): (state, bits given left, passes, visits)."""
    md, m, b = s
    if md == 'rest': return ('r0', 0, '1' * m + b), '', 0, 1
    if not b: return None
    c, r = b[0], b[1:]
    if md == 'r0': return (('r0', m + 1, r) if c == '0' else ('s1', m, r)), '', 0, 0
    if md == 's1': return (('ts', m + 2, r), '', 1, 0) if c == '0' else (('s2', m, r), '', 0, 0)
    if md == 's2': return (('rest', 0, '0' + r) if c == '1' else ('s1', 0, r)), '0' + '1' * (m + 1), 0, 0
    if md == 'ts':
        if c == '0': return ('t0', 0, r), '0' + '1' * m, 0, 0
        if len(b) < 2: return None
        if b[1] == '0': return ('rest', 0, '0' + '1' * (m - 1) + b[2:]), '01', 0, 0
        return ('rest', m + 1, '0' + b[2:]), '', 0, 0
    if md == 't0': return (('t0', 0, r), '0', 0, 0) if c == '0' else (('t1', 0, r), '', 0, 0)
    if md == 't1': return (('rest', 1, '0' + r) if c == '1' else ('t2', 0, r)), '', 0, 0
    if md == 't2': return (('rest', 0, '0' + r) if c == '1' else ('s1', 0, r)), '01', 0, 0


@lru_cache(None)
def feed(s, x):
    """Give the bits x to a break: (state, bits given left, passes, visits)."""
    s = (s[0], s[1], s[2] + x); out = ''; p = v = 0
    while True:
        r = mv(s)
        if r is None: return s, out, p, v
        s, o, dp, dv = r; out += o; p += dp; v += dv


START = feed(('ts', 2, ''), '')[0]


def measure(x):
    """v - p after each bit of x."""
    a = b = START; t = 0; h = [0]
    for c in x:
        a, o, p, _ = feed(a, c); b, _, _, v = feed(b, o); t += v - p; h.append(t)
    return h


def parse(c):
    """Tape text to the list of gap words."""
    out = []; i = seg = 0; n = len(c)
    while True:
        while i + 1 < n and c[i + 1] == '1': i += 2
        if i + 1 >= n: out.append(c[seg:i:2]); return out
        j = i
        while c[j] == '1': j -= 2
        assert j >= seg
        out.append(c[seg:j + 1:2]); i = seg = j + 1


def cells(g):
    return (''.join('1'.join(w) for w in g) + '1').strip('0')


PLAIN = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char T[1<<24];
int main(int c,char**v){long n=strlen(v[1]),h=1<<23,t=0,M=atol(v[2]);int s=4;
for(long i=0;i<n;i++)T[h-n+i]=v[1][i]-48;
const char*P="1RB0LC1RC1RA0RD1LE1RE1RF1LC0RB---1RD";
while(t<M){const char*q=P+6*s+3*T[h];if(*q=='-'){printf("HALT %ld\n",t);return 0;}
T[h]=*q-48;h+=q[1]=='R'?1:-1;s=q[2]-65;t++;}
puts("on");}
'''  # tape text, head in state E on the blank just right of it


def tools():
    d = tempfile.mkdtemp()
    open(d + '/plain.c', 'w').write(PLAIN)
    subprocess.check_call(['gcc', '-O2', '-o', d + '/plain', d + '/plain.c'])
    subprocess.check_call(['g++', '-O2', '-o', d + '/breaks', HERE + '/../c/breaks.cpp'])
    return d


def text(d, rec):
    return subprocess.run([d + '/breaks', str(rec), '0', '0'], capture_output=True, text=True).stdout.split('\n')[0]


def real():
    d = tools(); gaps = set()
    for i in range(60):
        gaps |= {g for g in parse(text(d, 2000 + 700 * i))[1:-1] if len(g) >= 20}
    worst = 0; rate = []
    for g in gaps:
        h = measure(g); hi = 0
        for x in h: hi = max(hi, x); worst = min(worst, x - hi)
        if len(g) >= 200: rate.append(h[-1] / len(g))
    print(f'{len(gaps)} gaps, {sum(map(len, gaps))} bits; largest drop inside a gap {-worst}; '
          f'gain per bit in gaps of 200 bits or more: {min(rate):.3f} to {max(rate):.3f}')
    for w in ['011', '0011011', '00011011']:
        n = 0
        while any((w * (n + 1))[i:i + n] in g for g in gaps for i in range(len(w))): n += 1
        print(f'longest stretch of ({w})^oo in a gap: {n - 1} bits')


def patterns():
    """w^oo read by A, its output read by B, from every pair of states met on short words: the smallest measure."""
    states = [START]
    for s in states:
        for c in '01':
            t = feed(s, c)[0]
            if t[1] <= 2 and t not in states: states.append(t)
    for w in ['011', '0011011', '00011011', '01011', '0011']:
        best = None
        for s0 in states:
            for b0 in states:
                s, b = s0, b0; seen = {}; tp = tv = i = 0; out = ''
                while (s, b) not in seen and i < 400:
                    seen[s, b] = (i, tp, tv, len(out))
                    s, o, p, _ = feed(s, w); b, _, _, v = feed(b, o); tp += p; tv += v; out += o; i += 1
                if (s, b) not in seen: continue
                j, p0, v0, l0 = seen[s, b]; y = out[l0:]; n = (i - j) * len(w)
                r = ((tv - v0 - tp + p0) / n, i - j, y, tp - p0, tv - v0, y in w * 99)
                if best is None or r[0] < best[0]: best = r
        g, k, y, p, v, same = best
        print(f'({w})^{k}: written {y}{" (the same pattern)" if same else ""}, passes {p}, visits needed {v}')


def rnd(n, limit=10 ** 8):
    from concurrent.futures import ThreadPoolExecutor
    random.seed(2); d = tools(); G = parse(text(d, 2002))
    run = lambda g: subprocess.run([d + '/plain', cells(g), str(limit)], capture_output=True, text=True).stdout.split()
    print('the tape itself:', *run(G))
    for k in range(1, len(G) - 1):
        gs = [G[:k] + [''.join(random.choice('01') for _ in G[k])] + G[k + 1:] for _ in range(n)]
        with ThreadPoolExecutor(4) as ex: h = [int(r[1]) for r in ex.map(run, gs) if r[0] == 'HALT']
        print(f'gap {k}, {len(G[k])} bits: {len(h)} of {n} halt' + (f', the last after {max(h)} steps' if h else ''), flush=True)


if __name__ == '__main__':
    m = sys.argv[1] if len(sys.argv) > 1 else ''
    if m == 'real': real()
    elif m == 'patterns': patterns()
    elif m == 'random': rnd(int(sys.argv[2]))
    else: print(__doc__)
