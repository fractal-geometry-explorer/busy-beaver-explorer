# G05 macro machine (Macro.lean mstep) and G07 digit map (Wave.lean next), compared.
def addH(k, ls):
    if not ls: return [] if k == 0 else [k]
    return [ls[0] + k] + ls[1:]
def mstep(b, ls, rs):
    if b == 0: return 'halt'
    if b % 2 == 0:
        l = addH(b // 2, ls)
        if not l: return 'stuck'
        return (l[0], l[1:], [0] + addH(b // 2, rs))
    l = addH(b // 2, ls)
    if not l: return 'halt'
    if l[0] == 0: return 'stuck'
    r = addH(3, addH(b // 2, rs))
    if not all(x >= 1 for x in r): return 'stuck'
    full = list(reversed(r)) + l
    return (full[0], full[1:], [])
def waveL(a, ps):
    while True:
        if a == 1: return None
        if a % 2 == 1: ps = [a // 2 + 1] + ps; a = a // 2
        else: return list(reversed(ps)) + [a // 2 + 3, a // 2]
def wave(a, rs, ps):
    while True:
        if not rs: return waveL(a, ps)
        y, rs = rs[0], rs[1:]
        if a % 2 == 1: a, ps = y + a // 2, [a // 2 + 1] + ps
        else: return list(reversed(ps)) + [a // 2 + 3, y + a // 2] + rs
def nxt(ds): return wave(ds[0] + 61, ds[1:], [])
import sys
if __name__ != "__main__": pass
if __name__ == "__main__":
    # G05 sweep starts (rs == [])
    s = (3, [], []); starts = []
    for i in range(200000):
        if s[2] == [] : starts.append([s[0]] + s[1])
        s = mstep(*s)
    ds = [26, 13, 9, 6]; g7 = []
    for i in range(400):
        g7.append(ds); ds = nxt(ds)
    # look for G07 lists inside G05 sweep starts: G05 list = prefix + ds
    sset = {}
    for j, L in enumerate(starts):
        sset.setdefault(tuple(L), j)
    for k, ds in enumerate(g7[:12]):
        hits = [(j, L[:len(L)-len(ds)]) for j, L in enumerate(starts) if L[len(L)-len(ds):] == ds and len(L) >= len(ds)]
        print(k, ds, hits[:4])
