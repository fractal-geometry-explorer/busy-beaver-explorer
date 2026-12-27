"""The tape at left-end visits as a list of units.  usage: ./snap 1e9 > snap.txt ; python3 units.py snap.txt [from_step]

A unit is 111 (01)^(k/2) 0^j with j = 2 or 4, optionally followed by a satellite: an odd alternating stretch and 0000.
Units are separated by alternating gaps.  Prints the grammar check, the unit kinds, the gap parities, the cycle of
the first unit, the periods of the first six units in the longest stretches with a constant number of units, and
where units appear and disappear."""
import sys, collections

def parse(t):
    num = lambda x: x.isdigit()
    i = 0; units = []; gaps = []; g = 0
    if num(t[0]): g = int(t[0]); i = 1
    gaps.append(g)
    while i < len(t):
        if t[i] != 'I3': return None
        i += 1; k = 0
        if i < len(t) and num(t[i]): k = int(t[i]); i += 1
        if i >= len(t) or t[i] not in ('O2', 'O4'): return None
        j = int(t[i][1]); i += 1; sat = 0
        if i + 1 < len(t) and num(t[i]) and int(t[i]) % 2 == 1 and t[i + 1] == 'O4': sat = int(t[i]); i += 2
        g = 0
        if i < len(t) and num(t[i]): g = int(t[i]); i += 1
        units.append((k, j, sat)); gaps.append(g)
    return units, gaps

def code(u): return "%d/%d%s" % (u[0], u[1], ('+%d' % u[2]) if u[2] else '')

def period(seq):
    for p in range(1, len(seq) // 3 + 1):
        if all(seq[i] == seq[i + p] for i in range(len(seq) - p)): return p
    return None

if __name__ == "__main__":
    frm = float(sys.argv[2]) if len(sys.argv) > 2 else 1e6
    rows = []; steps = []; bad = 0; total = 0
    for line in open(sys.argv[1]):
        f = line.split()
        if int(f[0]) < frm: continue
        total += 1; r = parse(f[1:])
        if r is None: bad += 1; continue
        rows.append(r); steps.append(int(f[0]))
    print("left-end visits from step %g: %d, not a list of units: %d" % (frm, total, bad))
    kinds = collections.Counter(); par = collections.Counter(); first = collections.Counter(); last = collections.Counter(); sats = collections.Counter()
    for U, G in rows:
        for u in U: kinds[(u[0], u[1])] += 1; sats[u[2]] += 1
        first[G[0] % 2] += 1; last[G[-1]] += 1
        for g in G[1:-1]: par[g % 2] += 1
    print("unit kinds (k, j): count", sorted(kinds.items()))
    print("satellite offsets:", sorted(sats.items()))
    print("inner gaps by parity:", dict(par), " first gap by parity:", dict(first))
    print("last gap (to blank tape):", sorted(last.items()))
    print("units per visit: min %d max %d" % (min(len(r[0]) for r in rows), max(len(r[0]) for r in rows)))
    tr = collections.Counter()
    for a, b in zip(rows, rows[1:]): tr[(code(a[0][0]), code(b[0][0]))] += 1
    print("first unit, visit to visit:", sorted(tr.items(), key=lambda x: -x[1]))
    tab = collections.defaultdict(collections.Counter)
    for (U0, G0), (U1, G1) in zip(rows, rows[1:]):
        if len(U0) != len(U1): continue
        for i in range(1, len(G0) - 1): tab[(U0[i - 1], U1[i - 1], U0[i], U1[i])][G1[i] - G0[i]] += 1
    amb = sum(1 for v in tab.values() if len(v) > 1)
    print("gap change as a function of the two neighbours' changes: %d cases, %d with more than one value" % (len(tab), amb))
    segs = []; start = 0; loc = collections.Counter()
    for i in range(1, len(rows) + 1):
        if i == len(rows) or len(rows[i][0]) != len(rows[i - 1][0]):
            segs.append((start, i)); start = i
            if i < len(rows):
                a, b = rows[i - 1], rows[i]; d = len(b[0]) - len(a[0]); m = 0
                while m < min(len(a[0]), len(b[0])) and a[0][-1 - m] == b[0][-1 - m] and a[1][-1 - m] == b[1][-1 - m]: m += 1
                loc[(d, 'at the right end' if m == 0 else 'inside')] += 1
    print("changes of the number of units:", sorted(loc.items()))
    for a, b in sorted(segs, key=lambda s: s[0] - s[1])[:6]:
        out = []
        for idx in range(min(6, len(rows[a][0]))):
            seq = []; lastc = None
            for r in rows[a:b]:
                c = code(r[0][idx])
                if c != lastc: seq.append(c); lastc = c
            p = period(seq)
            out.append("u%d: period %s, %d changes%s" % (idx + 1, p, len(seq), (' (' + ' '.join(seq[:p]) + ')') if p and a == sorted(segs, key=lambda s: s[0] - s[1])[0][0] else ''))
        print("steps %.4g to %.4g, %d visits, %d units:\n   " % (steps[a], steps[b - 1], b - a, len(rows[a][0])) + '\n   '.join(out))
