import sys
def comp(t, maxp=20):
    # greedy repeat compression of token list
    out = []; i = 0; n = len(t)
    while i < n:
        best = None
        for p in range(1, maxp + 1):
            if i + 2 * p > n: break
            r = 1
            while t[i + r * p:i + (r + 1) * p] == t[i:i + p]: r += 1
            if r >= 2 and (best is None or r * p > best[0] * best[1]): best = (r, p)
        if best and best[0] * best[1] >= 4:
            r, p = best; out.append('(' + ' '.join(map(str, t[i:i + p])) + ')^%d' % r); i += r * p
        else: out.append(str(t[i])); i += 1
    return ' '.join(out)
if __name__ == '__main__':
    fn = sys.argv[1]; sel = sys.argv[2] if len(sys.argv) > 2 else None
    lines = open(fn).read().split('\n')[:-1]
    idx = [int(x) for x in sys.argv[3:]] if len(sys.argv) > 3 else range(len(lines))
    for i in idx:
        a, b = lines[i].split(':')
        if sel and sel != '-' and a.split()[1] != sel: continue
        print(a.strip(), ':', comp([int(x) for x in b.split()]))
