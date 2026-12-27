"""The rows of units in the real run, at the left-end visits listed by snap.c (from step 10^6 on), as input for rowgroups.cpp.
Units CUT or more cells apart are apart; a piece that is not in the unit list is a close group.
usage: python3 realrows.py snap.txt left_units.txt CUT groups_out.txt rows_out.txt
groups_out: the different close groups; rows_out: the rows with two or more of them, from the first group to the last, wide gaps
shortened to CUT to CUT+3 cells of the same length mod 4 (the units in front of the first group are left out).  Most frequent first."""
import sys, collections
from rightrun import cells
usual = {l.split()[0] for l in open(sys.argv[2])}; CUT = int(sys.argv[3])
groups = collections.Counter(); rows = collections.Counter(); number = collections.Counter(); memo = {}
for line in open(sys.argv[1]):
    a = line.split()
    if not a[0].isdigit() or int(a[0]) < 10**6: continue
    units = []; cur = []
    for x in a[1:]:
        if x[0] in 'IO' or int(x) + 2 < CUT: cur.append(x); continue       # a gap of k cells is an alternating run of k + 2
        t = tuple(cur); cur = []
        if t not in memo: memo[t] = cells(t)
        if memo[t]: units.append((memo[t], int(x)))
    at = [i for i, u in enumerate(units) if u[0] not in usual]; number[len(at)] += 1
    for i in at: groups[units[i][0]] += 1
    if len(at) < 2: continue
    s = units[at[0]][0]
    for i in range(at[0] + 1, at[-1] + 1):
        for _ in range(CUT - 2 + (units[i - 1][1] - CUT + 2) % 4): s += str(1 - int(s[-1]))
        assert s[-1] != units[i][0][0]; s += units[i][0]
    rows[s] += 1
print('visits by number of close groups:', sorted(number.items()), '; different groups', len(groups), ', different rows with two or more', len(rows))
for f, c in ((sys.argv[4], groups), (sys.argv[5], rows)): open(f, 'w').write(''.join(s + ' 0\n' for s, _ in c.most_common()))
