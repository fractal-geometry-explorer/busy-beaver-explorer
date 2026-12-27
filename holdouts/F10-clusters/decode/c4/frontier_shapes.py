# Is the frontier finite-state?  (README, "The frontier is not finite-state")
# usage: ./qsim2 1000000 9 12 > words.txt ; python3 frontier_shapes.py words.txt
# Counts the distinct frontier words under three abstractions: (1) sizes above 3 reduced to odd/even,
# (2) also runs of clean blocks collapsed to B, (3) also runs of unit blocks collapsed to U.
import sys, re, collections
seen = [set(), set(), set()]; C = collections.Counter(); lens = collections.Counter(); spare = collections.Counter(); res = collections.Counter()
marks = {1000, 3000, 10000, 30000, 100000, 300000, 1000000, 3000000}
for i, l in enumerate(open(sys.argv[1])):
    h, t = l.split('|'); h = h.split(); a = []
    for x in t.split():
        m = re.fullmatch(r'(\w+)((?:_\d+)|\$)?', x); n, z = m.group(1), m.group(2) or ''
        if n.isdigit() and int(n) > 3: n = 'O' if int(n) % 2 else 'E'
        a.append(n + z)
    s = ' '.join(a); s2 = re.sub(r'(?:\b[O3] 1\b ?)+', 'B ', s + ' ').strip(); s3 = re.sub(r'(?:\b1 1\b ?)+', 'U ', s2 + ' ').strip()
    seen[0].add(s); seen[1].add(s2); seen[2].add(s3); C[s3] += 1
    lens[int(h[3])] += 1; spare[int(h[1]) - 3 * int(h[2])] += 1; res[int(h[4])] += 1
    if i + 1 in marks: print('%8d visits: distinct frontier words %6d, %6d, %6d' % (i + 1, len(seen[0]), len(seen[1]), len(seen[2])))
print('%8d visits: distinct frontier words %6d, %6d, %6d' % (i + 1, len(seen[0]), len(seen[1]), len(seen[2])))
tot = sum(C.values())
print('share of visits covered by the 50, 200, 1000 commonest words (abstraction 3): %.3f %.3f %.3f' % tuple(sum(c for _, c in C.most_common(k)) / tot for k in (50, 200, 1000)))
print('frontier length in pairs: share at least 10, 20, 30, 40: ' + ' '.join('%.5f' % (sum(c for k, c in lens.items() if k >= x) / tot) for x in (10, 20, 30, 40)), '; longest', max(lens))
print('T - 3*(clean blocks): min %d max %d' % (min(spare), max(spare)), '; reservoir pairs: max', max(res))
