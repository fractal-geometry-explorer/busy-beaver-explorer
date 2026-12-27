"""The pairs 00 1 00 made in the runs, what became of them, and the ground to the right of each 0000 (README, section 12).
usage: meetrun TABLE stages AC 0 13 0 1 2 45 log > LOG   for each line `TABLE AC NAME` of c/nine.txt but the last, then
       python3 holdouts/halving-cascade/py/rule.py LOG..."""
import collections
import sys


def runs(word, start):
    """defects going left from cell `start` of word: (ground in front, colour, length)"""
    out, g, j = [], 0, start
    while j > 0:
        e = j
        while e > 0 and word[e - 1] == word[j]:
            e -= 1
        if e < j:
            out.append((g, word[j], j - e + 1))
            g = 0
        else:
            g += 1
        j = e - 1
    return out


def defects(cells, clusters):
    """the row left of the pair: from the cells near it, or if nothing is there from the clusters further away"""
    near = runs(cells[:80], 79)
    if near:
        return near
    out, g = [], 0
    for c in clusters:
        gap, w = c.split(':')
        if len(w) >= 3000:
            break
        d = runs(w, len(w) - 1)
        if not d:
            break
        out.append((g + int(gap) + d[0][0],) + d[0][1:])
        out += d[1:]
        g = 0
    return out


pairs = []
for f in sys.argv[1:]:
    for line in open(f):
        a = line.split()
        if a[0] == 'B':
            pairs.append([float(a[2]), 0, defects(a[1], a[4:])])
        elif a[0] in ('1', '2', '3') and pairs and int(a[0]) == pairs[-1][1] + 1:
            pairs[-1][1] += 1
table = collections.defaultdict(lambda: [0] * 4)
gaps, first = collections.Counter(), collections.Counter()
for size, heads, row in pairs:
    e = 0
    while size >= 10 ** (e + 3):
        e += 3
    for k in range(heads + 1):
        table[e][k] += 1
    right = 'the pair'
    for i, (g, colour, n) in enumerate(row):
        if i == 0:
            first[colour * min(n, 4), g % 4, 'turns' if heads else 'passes'] += 1
        if colour == '0' and n == 4:
            gaps[right, g % 4] += 1
        right = colour * n
for e in sorted(table):
    print('steps 10^%d to 10^%d: pairs %d, first head turned %d, second %d, third %d' % (e, e + 3, *table[e]))
print('nearest defect, ground mod 4, first head:', *('%s %d %s %d;' % (*k, n) for k, n in sorted(first.items())))
print('ground mod 4 right of a 0000, up to:', *('%s %d: %d;' % (*k, n) for k, n in sorted(gaps.items())))
