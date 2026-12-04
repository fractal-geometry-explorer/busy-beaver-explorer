#!/usr/bin/env python3
"""counters-a family: validate the macro simulator ../c/msim_ca.c (holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/
c/msim.c plus a configurable run capacity and a quiet output mode) against the direct simulator tools/c/tmrun.c on
the machines of this family, then run it far.  Same comparison as that folder's py/check_msim.py: run msim to about
N steps, run tmrun exactly as many steps, compare state, head position and tape (zeros at the ends trimmed).

usage: python3 check_msim_ca.py check [STEPS]           (default 1e9)
       python3 check_msim_ca.py checkone MACHINE STEPS
       python3 check_msim_ca.py run MACHINE STEPS [K]     final configuration (whole tape)
       python3 check_msim_ca.py deep MACHINE STEPS [CAP]  quiet run: progress lines, then END / CAP / HALT
"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get('BBE', '/home/user/bbe')
MSIM = os.path.join(HERE, '..', 'c', 'msim_ca.c')
K = {
    '1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF': 8,
    '1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF': 8,
    '1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC': 8,
    '1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB': 8,
    '1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD': 7,
}
def build(src, name):
    exe = os.path.join(tempfile.gettempdir(), 'ca_' + name)
    subprocess.run(['gcc', '-O2', '-o', exe, src], check=True)
    return exe
def expand_rle(tokens):
    cells, head = [], None
    for t in tokens:
        if '>' in t:
            st, v = t.split('>'); head = (len(cells), st); t = v
        if '^' in t:
            v, n = t.split('^'); cells += [v] * int(n)
        else:
            cells.append(t)
    return ''.join(cells), head
def trim(s, h):
    lead = len(s) - len(s.lstrip('0'))
    return s.strip('0'), h - lead
def msim_run(msim, m, steps, k=None):
    return subprocess.run([msim, m, str(k or K[m]), str(steps), '-', str(10 ** 18)], capture_output=True, text=True,
                          check=True).stdout.strip().split('\n')[-1]
def check(m, steps, msim, tmrun):
    o = msim_run(msim, m, steps).split()
    n, st = int(o[2]), o[3]
    i = o.index('|')
    ex = lambda ts: ''.join(t.split('^')[0] * int(t.split('^')[1]) if '^' in t else t for t in ts)
    left, right = ex(o[4:i]), ex(o[i + 1:])
    h = len(left) if st[1] == '>' else len(left) - 1
    d = subprocess.run([tmrun, m, str(n), 'every', str(n)], capture_output=True, text=True,
                       check=True).stdout.split('\n')[0].split()
    tape, (hd, sd) = expand_rle(d[1:])
    ok = trim(left + right, h) == trim(tape, hd) and st[0] == sd
    print(f'{m} (blocks of {K[m]}): {n} steps, macro and direct {"agree" if ok else "DIFFER"}', flush=True)
    return ok
if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    msim = build(MSIM, 'msim')
    if a[0] == 'check':
        tmrun = build(os.path.join(ROOT, 'tools', 'c', 'tmrun.c'), 'tmrun')
        steps = a[1] if len(a) > 1 else '1e9'
        sys.exit(0 if all([check(m, steps, msim, tmrun) for m in K]) else 1)
    elif a[0] == 'checkone':
        tmrun = build(os.path.join(ROOT, 'tools', 'c', 'tmrun.c'), 'tmrun')
        sys.exit(0 if check(a[1], a[2], msim, tmrun) else 1)
    elif a[0] == 'run':
        print(msim_run(msim, a[1], a[2], int(a[3]) if len(a) > 3 else None))
    elif a[0] == 'deep':
        env = dict(os.environ, MSIM_QUIET='1', MSIM_CAP=a[3] if len(a) > 3 else str(1 << 22))
        side = 'r' if a[1].startswith('1RB0LE_0RC---') else 'l'
        subprocess.run([msim, a[1], str(K[a[1]]), a[2], '-', '2000', side], env=env)
