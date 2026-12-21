import sys, re, collections
from macro2 import run
from macro import fmt
cnt = collections.Counter(); ex = {}
def wallform(g):
    # g items; find rightmost bare cell
    idx = None
    for i in range(len(g)-1, -1, -1):
        if g[i][0] == 'c': idx = i; break
    if idx is None: return 'GEN-ONLY ' + re.sub(r'\d+','#',fmt(g[:2]))
    j = idx
    while j > 0 and g[j-1][0] == 'c': j -= 1
    lo = max(0, j - 3); hi = min(len(g), idx + 3)
    return re.sub(r'\d+', '#', fmt(g[lo:hi]))
def lg(r, s, g):
    k = wallform(g); cnt[k] += 1
    if k not in ex: ex[k] = (r, fmt(g)[-250:])
run(float(sys.argv[1]), wall=float(sys.argv[2]), log=lg)
for k, c in cnt.most_common(): print(c, '|', k, '|', ex[k][0], ex[k][1][-120:])
print(len(cnt))
