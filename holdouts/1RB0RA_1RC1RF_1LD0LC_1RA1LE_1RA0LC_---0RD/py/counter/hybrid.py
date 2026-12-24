#!/usr/bin/env python3
"""Jump-ahead run of 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD.

Between counter overflows a sweep only adds 3^j to the count Q and one copy of 1101 on the right, so those sweeps
are skipped by arithmetic. The sweep in which the count overflows is replayed cell by cell with ./gsim (from the
exact tape, with the right part shortened to 30 copies, which the overflow never looks at), and so is every sweep
whose tape is not in the usual form. Checked against the direct run (sweeplog.c): same sweep number, counter width
and count at every overflow in the first 10^11 steps.

usage: hybrid.py START_TAPE MAX_WIDTH      (START_TAPE: a tape line of sweeplog.c with a 0 appended)
build: gcc -O3 -o gsim gsim.c
"""
import os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
NF = re.compile(r'(10110|)((?:1[01]0110)*)111011101110(1[01]0)((?:1101)+)(1?)(00?)((?:1110)*)((?:1101)*)1100')

def parse(t):
    """Usual form: counter digits, 1110^3, flag, frozen block (shifted by one cell or not), ternary digits, right part."""
    m = NF.fullmatch(t)
    if not m: return None
    L, cnt, flag, fr, p, z, T, R = m.groups()
    if (p, z) not in (('', '00'), ('1', '0')): return None
    k = len(cnt) // 6
    digs = ''.join('1' if cnt[i + 1] == '1' else '0' for i in range(0, len(cnt), 6))
    return dict(L=L, k=k, Q=4 * (int(digs, 2) if digs else 0) + 2 * (flag == '110') + (1 if p else 0),
                F=len(fr) // 4, j=len(T) // 4, n=len(R) // 4)

def build(s):
    v, flag, val = s['Q'] & 1, (s['Q'] >> 1) & 1, s['Q'] >> 2
    digs = format(val, '0%db' % s['k']) if s['k'] else ''
    cnt = ''.join('110110' if d == '1' else '100110' for d in digs)
    return (s['L'] + cnt + '111011101110' + ('110' if flag else '100') + '1101' * s['F'] + ('1' if v else '')
            + ('0' if v else '00') + '1110' * s['j'] + '1101' * s['n'] + '1100')

def sweep(t):
    assert t.endswith('1100')
    out = subprocess.run([os.path.join(HERE, 'gsim'), t[:-1] + '111^0', 'C', '400000000000', '1'], capture_output=True,
                         text=True, env={'RAW': '1'}).stdout.strip().split('\n')[-1]
    p = out.split()
    if p[0] in ('HALT', 'TIMEOUT'): return None, out
    return p[2], int(p[0])

def main():
    t = re.sub(r'\[(\d{4})\^(\d+)\.(\d)\]', lambda m: m.group(1) * int(m.group(2)) + m.group(1)[:int(m.group(3))], sys.argv[1])
    maxk = int(sys.argv[2]); n_off = 0; sweeps = 0
    while True:
        s = parse(t)
        if s is None:
            print('sweep', sweeps, 'other form', re.sub(r'(1101){20,}', lambda m: '[1101^%d]' % (len(m.group(0)) // 4), t), flush=True)
            t2, st = sweep(t)
            if t2 is None: print('END', st); break
            t = t2; sweeps += 1; continue
        b = 3 ** s['j']; cap = 2 ** (s['k'] + 2) - 1
        m = (cap - s['Q']) // b
        s['Q'] += b * m; n_off += m; sweeps += m
        n_off += s['n'] - 30; s['n'] = 30
        print('sweep', sweeps, 'before overflow:', 'L' if s['L'] else '-', 'width', s['k'], 'Q', s['Q'], 'of', cap,
              'frozen', s['F'], 'ternary digits', s['j'], 'right', s['n'] + n_off, flush=True)
        if s['k'] > maxk: break
        t0 = time.time(); t2, st = sweep(build(s))
        if t2 is None: print('END', st); break
        t = t2; sweeps += 1
        s2 = parse(t)
        print('   after:', ' '.join(map(str, ('L' if s2['L'] else '-', 'width', s2['k'], 'Q', s2['Q'], 'frozen', s2['F'],
              'ternary digits', s2['j'], 'right', s2['n'] + n_off))) if s2 else 'other form', '| steps', st, flush=True)

if __name__ == '__main__':
    main()
