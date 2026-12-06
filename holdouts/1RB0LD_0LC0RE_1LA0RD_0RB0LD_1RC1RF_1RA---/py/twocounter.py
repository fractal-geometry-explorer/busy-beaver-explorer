"""Data for the two-counter page (pages/holdouts/<machine>/two-counters.html).

usage: python3 py/twocounter.py TC_TXT > ../../pages/holdouts/<machine>/two-counters.json
  TC_TXT is the output of c/twocounter.c (snapshots at events = state A on cell 65, left-end visits, E1s,
  1 1 1 windows).  The page decodes every snapshot itself; this script only packs the data and, per period
  (between two left-end visits), checks the bookkeeping identity

      alpha*H + low - beta*n  is constant over all snapshots of one phase,   n = R + (3^k - 1)/2

  (H, low: the binary counters left of the head; R: the base-3 digits right of the head after the last junk digit,
  k of them; n is R read in bijective base 3).  It records the (alpha, beta) found, or null.
"""
import json, re, sys
from fractions import Fraction as F

RD = {'001': 0, '011': 1, '010': 2}


def pairs(l):
    ch = []; s = l
    while len(s) >= 2: ch.append(s[-2:]); s = s[:-2]
    if s: ch.append(s)
    m = {'00': '.', '10': 'x', '01': 'y', '11': '#', '0': '0', '1': '1'}
    return ''.join(m[c] for c in ch[::-1])


def decode(ev, lo, tape):
    h = 65 - lo; L = tape[:h].lstrip('0'); R = tape[h:].rstrip('0')
    m = re.match(r'^1((?:y[.y])*)(?:yx((?:x[.x])*))?(.*)$', pairs(L))
    if not m: return None
    g1, g2 = m.group(1), m.group(2) or ''
    H = int(''.join('1' if g1[i + 1] == 'y' else '0' for i in range(0, len(g1), 2)) or '0', 2)
    lb = ''.join('1' if g2[i + 1] == 'x' else '0' for i in range(0, len(g2), 2))
    body = R[3:]
    if not body.endswith('01') or (len(body) - 2) % 3: return None
    ds = [body[i:i + 3] for i in range(0, len(body) - 2, 3)]
    last = max([i for i, d in enumerate(ds) if d not in RD], default=-1)
    dig = ds[last + 1:]
    Rv = sum(RD[d] * 3 ** i for i, d in enumerate(dig))
    return dict(ev=ev, H=H, w=len(lb), low=int(lb or '0', 2), ph=R[:3], n=Rv + (3 ** len(dig) - 1) // 2)


def fit(rs):
    byph = {}
    for r in rs: byph.setdefault(r['ph'], []).append(r)
    groups = [g for g in byph.values() if len(g) >= 3]
    if not groups: return None
    g0 = max(groups, key=len)
    for an in range(1, 65):
        for ad in (1, 2, 3, 4, 6, 8, 9):
            a = F(an, ad); r0, r1 = g0[0], g0[-1]
            if r1['n'] == r0['n']: return None
            b = (a * (r1['H'] - r0['H']) + r1['low'] - r0['low']) / (r1['n'] - r0['n'])
            if all(len({a * r['H'] + r['low'] - b * r['n'] for r in g}) == 1 for g in groups):
                return dict(alpha=[a.numerator, a.denominator], beta=[b.numerator, b.denominator],
                            checked=sum(len(g) for g in groups),
                            const={g[0]['ph']: str(a * g[0]['H'] + g[0]['low'] - b * g[0]['n']) for g in groups})
    return None


def main():
    snaps, visits, e1, wins, per = [], [], [], [], []
    end = None
    for line in open(sys.argv[1]):
        p = line.split()
        if p[0] == 'V':
            t, ev, pos, st, lo, tape = int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), p[6]
            assert pos == 65 and st == 0
            snaps.append([t, ev, lo, tape.rstrip('0')])
        elif p[0] == 'L':
            visits.append([int(p[1]), int(p[2]), int(p[3])])
        elif p[0] == 'E1':
            t, ev, pos, st, lo, tape = int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), p[6]
            e1.append([t, ev, pos, lo, tape.rstrip('0')])
        elif p[0] == 'W':
            wins.append([int(p[1]), int(p[2]), int(p[3])])
        elif p[0] == 'P':
            per.append(dict(k=int(p[1]), born=int(p[2]), hist=[int(x) for x in p[3:8]], maxlife=int(p[8]),
                            atvisit=int(p[9]), atE1=int(p[10])))
        elif p[0] == 'END':
            end = int(p[1])
        elif p[0] == 'HALT':
            raise SystemExit('HALT ' + line)
    # periods: one per even left end (the visits come in pairs, 2 cells each)
    ends = sorted({s[2] for s in snaps}, reverse=True)
    for lo in ends:
        rs = [d for d in (decode(s[1], s[2], s[3]) for s in snaps if s[2] == lo) if d]
        f = fit(rs) if len(rs) >= 6 else None
        k = (-lo) // 2 - 9 if lo % 2 == 0 else None
        for P in per:
            if P['k'] == (-lo) // 2:
                P['lo'] = lo; P['fit'] = f; P['decoded'] = len(rs); P['snaps'] = sum(1 for s in snaps if s[2] == lo)
    out = dict(machine='1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---', engine=65, steps=end, events=snaps[-1][1] if snaps else 0,
               snaps=snaps, visits=visits, e1=e1, longwins=wins, periods=per)
    json.dump(out, sys.stdout, separators=(',', ':'))


if __name__ == '__main__':
    main()
