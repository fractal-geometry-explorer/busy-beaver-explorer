import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from group_pass import groups as pg, fmt
def cells(tokens):
    out = []
    for t in tokens:
        if '>' in t: break
        if '^' in t: c, k = t.split('^'); out.append(c * int(k))
        else: out.append(t)
    return ''.join(out)
def main():
    global C, slot, first, skip
    C = collections.Counter(); slot = collections.Counter(); first = {}; skip = 0
    for line in open(sys.argv[1]):
        if not line[:1].isdigit(): continue
        toks = line[:600].split(); n = int(toks[0])
        if len(line) > 600: toks = toks[:-1]
        s = cells(toks[1:])
        lead = len(s) - len(s.lstrip('1'))
        if lead % 2: s = '0' + s
        s = s[:200]
        g = pg(s)
        if not g: skip += 1; continue
        far = g[:-1][:4]
        key = fmt(far); C[key] += 1; first.setdefault(key, n)
        if far and far[0] == (1, 4) and len(far) > 1: slot[fmt([far[1]])] += 1
    print('skipped', skip, 'distinct far-4 forms', len(C)); print('slot after 1.4:', dict(slot))
    for k, v in sorted(C.items(), key=lambda kv: first[kv[0]]): print(first[k], v, k)
if __name__ == "__main__": main()
