#!/usr/bin/env python3
"""Fill the long block of one of the three machines, on a tape with a shorter block (README.md, "When the long block fills up").

usage: fill.py MACHINE                         lengths with nearly the same leading digits as the real block
       fill.py MACHINE LENGTH [BEFORE AFTER [CASES [JOBS]]]
          start BEFORE widths ahead of the filling, stop AFTER widths behind it, for every state of the small counters
          (or CASES of them, evenly spread); one line each: length, start width, counters, ok or HALT, last tape
       fill.py MACHINE sample CASES SEED [JOBS]
          random lengths from 60 to 420 with an error below 0.01, random counters, and 0 to 728 words more in the last run
       fill.py MACHINE shorts CASES SEED [JOBS]
          lengths 60 to 419 with an error below 0.01, random counters and 0 to 2999 words more in the last run, from 6 widths
          before the filling to 40 behind it: short blocks (5 to 5000 words behind the full one) seen in any width, and the end
       fill.py MACHINE survey CASES SEED [JOBS]
          fillings that are not like the real one: any length from 40 to 99, any counters, any size of the last run; from 6
          widths before the filling to 14 behind it. TIMEOUT: not finished in 40 seconds

The tape is the real one at a width where all forms have settled, with two changes: the block has LENGTH words, and the
width and the long run at the end are scaled down with it. Needs ./trio (see README.md) and mpmath.
"""
import itertools, math, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from mpmath import floor, log, mp, mpf, nint
mp.dps = 150
LOG3 = log(3) / log(2)
HERE = os.path.dirname(os.path.abspath(__file__))
WORDS = ['0001', '0011', '0111']


def counters(n): return ['11' + ''.join(x) for x in itertools.product(WORDS, repeat=n)]


# the block's real length; what stands before it; the words of a full block before it; the last run is RATIO * 2^width
M3HEADS = ['01101100110110' + a + b + c + '110011001100110011011011011011011'
           for a in ('0010', '1110') for b in ('0010', '0110', '1110') for c in ('0010', '0110', '1110')]
MACHINES = {
    1: dict(length=1334399889591204, front=['011011 (0110)^32 ' + z for z in counters(4)], extra=32, ratio=(16, 243), start=''),
    2: dict(length=150770949527755462791108053396729046683945292533386151093043727222282872688,
            front=['01100110011011 (0110)^150 ' + z for z in counters(2)], extra=150, ratio=(16, 27), start=''),
    3: dict(length=40722649899, front=M3HEADS, extra=0, ratio=(64, 243), start='E'),
}


def near(m, lo=60, hi=1500, n=8):
    """Lengths whose power of 3 has nearly the same ratio to a power of 2; with the error in that exponent."""
    t = MACHINES[m]['length'] * LOG3
    out = []
    for b in range(lo, hi):
        d = b * LOG3 - t
        out.append((abs(d - nint(d)), b))
    return [(b, float(d)) for d, b in sorted(out)[:n]]


def tape(m, length, before, front, back, more=0):
    M = MACHINES[m]
    w = int(floor((M['extra'] + length) * LOG3)) - before
    a, b = M['ratio']
    # machines 1 and 2: the tape at the end of an E stretch, so the next width begins; machine 3: at the end of an A stretch
    run = a * 2 ** w // b + more
    return f"{w if M['start'] else w + 1}{M['start']}", f"{front} (0110)^{length} {back} (0110)^{run} 011"


def short(t):
    def big(k): return k if len(k) <= 5 else f"2^{math.log2(int(k)):.2f}"
    t = re.sub(r'\^(\d+)', lambda x: '^' + big(x[1]), t)
    return re.sub(r'digits (\d+)', lambda x: 'digits ' + big(x[1]), t)


def survey(m, w, t):
    try:
        o = subprocess.run([os.path.join(HERE, 'trio'), 'from', w, '20', t], capture_output=True, text=True, timeout=40).stdout
    except subprocess.TimeoutExpired as e:
        o = (e.stdout or b'').decode() + '\nTIMEOUT'
    last = o.strip().split('\n')[-1]
    kind = last.split()[0] if last.startswith(('HALT', 'STOP', 'TIMEOUT')) else 'ok'
    return f"{kind} | {w} {t} | {short(last)}"


def shorts(m, length, front, back, more):
    w, t = tape(m, length, 6, front, back, more)
    try: o = subprocess.run([os.path.join(HERE, 'trio'), 'from', w, '46', t], capture_output=True, text=True, timeout=60).stdout
    except subprocess.TimeoutExpired as e: o = (e.stdout or b'').decode() + '\nTIMEOUT'
    lines = o.strip().split('\n')
    kind = next((x.split()[0] for x in lines if x.startswith(('HALT', 'STOP', 'TIMEOUT'))), 'ok')
    seen = set()
    for x in lines:
        r = x.split('right part ')[-1]; i = r.find(f'(0110)^{length} ')
        if i >= 0: seen |= {int(s) for s in re.findall(r'\(0110\)\^(\d+)', r[i + len(f'(0110)^{length} '):]) if 5 <= int(s) <= 5000}
    return f"{kind} short={sorted(seen)} | {length} {more} {front.split()[-1]} {back} | {short(lines[-1].split('right part ')[-1])}"


def run(m, length, before, after, front, back, more=0):
    w, t = tape(m, length, before, front, back, more)
    o = subprocess.run([os.path.join(HERE, 'trio'), 'from', w, str(before + after), t], capture_output=True, text=True).stdout
    lines = o.strip().split('\n')
    kind = next((x.split()[0] for x in lines if x.startswith(('HALT', 'STOP'))), 'ok')
    return f"{length} {w} {front.split()[-1]} {back} {kind} | {lines[-1].split(':')[0]} | {short(lines[-1].split('right part ')[-1])}"


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[2:3] == ['sample']:
        m, n, seed = int(sys.argv[1]), int(sys.argv[3]), int(sys.argv[4])
        rng = random.Random(seed)
        lengths = [b for b, d in near(m, 60, 420, 360) if abs(d) < 0.01]
        cases = [(rng.choice(lengths), rng.choice(MACHINES[m]['front']), rng.choice(counters(2)), rng.randrange(729)) for _ in range(n)]
        with ThreadPoolExecutor(int(sys.argv[5]) if len(sys.argv) > 5 else os.cpu_count()) as pool:
            for r in pool.map(lambda c: run(m, c[0], 10, 30, *c[1:]), cases): print(r, flush=True)
        sys.exit()
    if sys.argv[2:3] == ['shorts']:
        m, n, seed = int(sys.argv[1]), int(sys.argv[3]), int(sys.argv[4])
        rng = random.Random(seed)
        lengths = [b for b, d in near(m, 60, 420, 360) if abs(d) < 0.01]
        cases = [(rng.choice(lengths), rng.choice(MACHINES[m]['front']), rng.choice(counters(2)), rng.randrange(3000)) for _ in range(n)]
        with ThreadPoolExecutor(int(sys.argv[5]) if len(sys.argv) > 5 else os.cpu_count()) as pool:
            for r in pool.map(lambda c: shorts(m, *c), cases): print(r, flush=True)
        sys.exit()
    if sys.argv[2:3] == ['survey']:
        m, n, seed = int(sys.argv[1]), int(sys.argv[3]), int(sys.argv[4])
        rng = random.Random(1000 * m + seed)
        M, cases = MACHINES[m], []
        for _ in range(n):
            length = rng.randrange(40, 100)
            w = int((M['extra'] + length) * float(LOG3)) - 6
            cases.append((f"{w}{M['start']}", f"{rng.choice(M['front'])} (0110)^{length} {rng.choice(counters(2))} "
                          f"(0110)^{int(rng.uniform(.05, 1) * 2 ** w)} 011"))
        with ThreadPoolExecutor(int(sys.argv[5]) if len(sys.argv) > 5 else os.cpu_count()) as pool:
            for r in pool.map(lambda c: survey(m, *c), cases): print(r, flush=True)
        sys.exit()
    a = [int(x) for x in sys.argv[1:]]
    if len(a) == 1:
        for b, d in near(a[0]): print(b, f"{d:.6f}")
        sys.exit()
    m, length = a[:2]
    before, after = a[2:4] if len(a) > 3 else (10, 30)
    cases = list(itertools.product(MACHINES[m]['front'], counters(2)))
    if len(a) > 4: cases = [cases[i * len(cases) // a[4]] for i in range(min(a[4], len(cases)))]
    with ThreadPoolExecutor(a[5] if len(a) > 5 else os.cpu_count()) as pool:
        for r in pool.map(lambda c: run(m, length, before, after, *c), cases): print(r, flush=True)
