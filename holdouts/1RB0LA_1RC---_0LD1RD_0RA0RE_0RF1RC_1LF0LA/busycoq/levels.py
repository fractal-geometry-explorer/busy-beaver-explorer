"""Data for the translated-counter level page (pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.html).

Reads two epochsim traces (flags "mnt": MAX lines, and one N line with the whole tape left of the counter and the first
runs right of the head every time the digit count changes) and writes levels.json:

    g++ -O2 -o /tmp/es epochsim.cpp
    /tmp/es 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 1700000000 mnt > /tmp/H.txt     # about 1 min
    /tmp/es 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA 400000000 mnt > /tmp/S.txt      # about 9 min
    python3 levels.py /tmp/H.txt /tmp/S.txt ../../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.json

Each event is [macro, n, top, wall, round, digits, k, L, R]: digits as printed by epochsim (from the head outward,
m = -1); L is the tape left of the counter (wall last) as flat (symbol, length) pairs, delta-coded: keep the first k runs
of the previous event's L and append these; R is the first 12 runs right of the head. A length is an int, or "e<log2>"
when epochsim printed it as ~2^x. A round starts when the counter is rebuilt with at most 3 digits next to the fixed
prefix (base runs left of the wall: 6 for the holdout, 0 for the sibling) after a larger counter or a longer trail.
python3 levels.py check /tmp/H.txt /tmp/S.txt prints the peak of every round.
"""
import json, re, sys

H = '1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA'
S = '1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'


def val(s):
    return 'e%.3f' % float(s[3:]) if s.startswith('~2^') else int(s)


def runs(txt, cap=None):
    out = []
    for tok in txt.split():
        if tok.startswith('...'):
            break
        a, b = tok.split('^', 1)
        out.append([int(a), val(b)])
    return out[:cap] if cap else out


def pack(path, base, name):
    ev, mx = [], []
    rnd, prev, prevL = 0, None, []
    for line in open(path):
        if line.startswith('MAX'):
            m = re.match(r'MAX macro (\d+) jumps \d+ n=(\d+) tp=(\S) wall=(\S+)', line)
            mx.append([int(m[1]), int(m[2]), m[3], val(m[4])])
            continue
        if not line.startswith('N '):
            continue
        m = re.match(r'N macro (\d+) n=(\d+) tp=(\S) wall=(\S+) deb=(\d+) digits=(\S+) L:(.*) R:(.*)', line)
        n, deb = int(m[2]), int(m[5])
        if prev and deb == base and n <= 3 and (prev[0] > n or prev[1] != base):
            rnd += 1
        prev = (n, deb)
        L = runs(m[7])
        k = 0
        while k < min(len(L), len(prevL)) and L[k] == prevL[k]:
            k += 1
        ev.append([int(m[1]), n, m[3], val(m[4]), rnd, m[6], k, [x for r in L[k:] for x in r],
                   [x for r in runs(m[8], 12) for x in r]])
        prevL = L
    return dict(name=name, events=ev, max=mx)


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        for p, base, name in ((sys.argv[2], 6, H), (sys.argv[3], 0, S)):
            d = pack(p, base, name)
            peak = {}
            for e in d['events']:
                peak[e[4]] = max(peak.get(e[4], 0), e[1])
            print(name, len(d['events']), 'events,', len(peak), 'rounds; peaks:', *[peak[r] for r in sorted(peak)])
    else:
        out = dict(H=pack(sys.argv[1], 6, H), S=pack(sys.argv[2], 0, S))
        json.dump(out, open(sys.argv[3], 'w'), separators=(',', ':'))
