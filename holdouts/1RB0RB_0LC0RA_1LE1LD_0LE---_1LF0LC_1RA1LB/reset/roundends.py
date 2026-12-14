# Classify every round end (x = 0 bounce) printed by bounces.c by the low digit and the right side.
# usage: python3 roundends.py out_of_bounces.txt
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kp import lines
from collections import Counter
c = Counter()
for n, x, L, R in lines(sys.argv[1]):
    if x != 0: continue
    m = L.startswith('100') and re.fullmatch(r'((?:(?:10)*(?:1000|1100|0100))*)', L[3:])
    if not m: c['left not in digit form'] += 1; continue
    ds = [(len(g[0])//2, {'1000':0,'1100':1,'0100':2}[g[1]]) for g in re.findall(r'((?:10)*)(1000|1100|0100)', L[3:])]
    if not ds: c['no digits'] += 1; continue
    k, v = ds[-1]
    plain = re.fullmatch(r'00(?:10)*1?0*', R) is not None
    if v == 0: key = 'pop_g (proved)' if k >= 1 else 'low digit (0,0)'
    elif v == 2: key = 'low2b (proved)' if k >= 2 else 'low digit (%d,2)' % k
    else: key = 'transfer (proved)' if plain else 'low digit 1, separators on the right'
    c[key] += 1
for key, v in c.most_common(): print(v, key)
