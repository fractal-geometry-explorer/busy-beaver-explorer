"""The right end and the row of units in the real run, at the left-end visits listed by snap.c (from step 10^6 on).
A group ends where the next wall is 28 or more cells away, as in rightend.cpp (CUT 28); the last group is the right end.
usage: python3 rightrun.py snap.txt ordinary_units.txt shapes_out.txt     (shapes_out: input for rightend's CHECK)"""
import sys, collections
def cells(t):
    """tokens of one group -> cells; I3 = 111, O2 = 00, a number = that many alternating cells"""
    s = ''
    for x in t:
        if x[0] in 'IO': s += ('1' if x[0] == 'I' else '0') * int(x[1:])
        elif s: s += ''.join(str((int(s[-1]) + 1 + i) % 2) for i in range(int(x)))
    return s
if __name__ == '__main__':
    usual = {l.split()[0] for l in open(sys.argv[2]) if l.split()[1] == '0'}
    size = collections.Counter(); row = collections.Counter(); shapes = set(); memo = {}; n = ordinary = 0
    def get(g):
        if g not in memo: memo[g] = cells(g)
        return memo[g]
    for line in open(sys.argv[1]):
        a = line.split()
        if not a[0].isdigit() or int(a[0]) < 10**6: continue
        groups = []; cur = []
        for x in a[1:]:
            if x[0] not in 'IO' and int(x) >= 26: groups.append(tuple(cur)); cur = []
            else: cur.append(x)
        s = get(tuple(cur)); units = [u for u in map(get, groups) if u]
        n += 1; size[len(s) // 20 * 20] += 1; shapes.add(s.rstrip('0') + '0'); row.update(units); ordinary += all(u in usual for u in units)
    tot = sum(row.values())
    print('visits', n, 'shapes', len(shapes), 'longest', max(map(len, shapes)), 'visits by length', sorted(size.items()))
    print('visits with an ordinary row', ordinary, '; units in rows', tot, 'ordinary', sum(k for u, k in row.items() if u in usual))
    print('other units:', *('%s(%d)' % (u, k) for u, k in row.most_common(60) if u not in usual))
    open(sys.argv[3], 'w').write('\n'.join(sorted(shapes)) + '\n')
