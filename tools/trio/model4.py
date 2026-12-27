"""The digit map of Long4.lean (runD on dbls 6 (sched3 (2^k)))), run forward from width 13.

usage: python3 tools/trio/model4.py 30     # widths 13..29; width 29 takes about 3 minutes
The tables W, f (Digits3.lean) and W3, f3 (Block3.lean) are recomputed from the machine by digits3.py and block3.py.
The long block is kept as its low digits (up to the last nonzero one) and its length m. Prints m and the low digits
after each width, or where the map breaks off (a visit in E at a hole or past the last digit)."""
import sys, subprocess, re, os
here = os.path.dirname(os.path.abspath(__file__))
def table(script, name):
    txt = subprocess.run([sys.executable, os.path.join(here, script)], capture_output=True, text=True).stdout
    body = txt[txt.index(f'def {name} : Nat'):].split('\n\n')[0]
    out = {}
    for line in body.split('\n')[1:]:
        m = re.match(r'  \| (\d+) => (.*)', line)
        if m:
            v = m.group(2)
            out[int(m.group(1))] = int(v) if v.isdigit() else re.findall(r'\.([A-F])', v)
    return out
W2, f2 = table('digits3.py', 'W'), table('digits3.py', 'f')
W3, f3 = table('block3.py', 'W3'), table('block3.py', 'f3')
def bE(N): return 2 * (2 * N - f2.get(2 * N % 27, 0))
def vst(N): return bE(N // 2) % 81
def sched3(N):
    v = vst(N)
    return W3.get(v, []) + ['C'] * (2 * N // 27 - f3.get(v, 0) + len(W2.get(2 * N % 27, []))) + ['E'] * (bE(N) // 81)
class Break(Exception): pass
def inc(lo, m, i=0):
    while True:
        if i >= m: raise Break('E past the last digit')
        if i >= len(lo): lo.extend([0] * (i - len(lo) + 1))
        if lo[i] == 'h': raise Break('E at a hole')
        if lo[i] < 2: lo[i] += 1; return
        lo[i] = 0; i += 1
def look(lo, m):
    i = 0
    while i < len(lo) and lo[i] == 0: i += 1
    if i == len(lo): return m + 1
    if lo[i] == 1: lo[i] = 'h'
    elif lo[i] == 'h': lo[i] = 0
    else:
        lo[i] = 0
        for _ in range(4): inc(lo, m, i + 1)
    while lo and lo[-1] == 0: lo.pop()
    return m
def visits(s, n):
    # the word dbls n [s], generated lazily: C -> E E, E -> C
    if n == 0: yield s; return
    for t in (('E', 'E') if s == 'C' else ('C',)):
        yield from visits(t, n - 1)
lo, m = [2, 1, 2, 2, 1, 0, 2], 2675          # d13
for k in range(13, int(sys.argv[1])):
    try:
        for s0 in sched3(2 ** k):
            for s in visits(s0, 6):
                if s == 'C': m = look(lo, m)
                else: inc(lo, m)
    except Break as e:
        print('breaks off in width', k, ':', e); break
    print(k, 'm', m, 'low digits', lo, flush=True)
