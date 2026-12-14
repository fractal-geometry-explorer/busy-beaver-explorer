import sys, re, collections
def load(fn):
    L, R = collections.Counter(), collections.Counter()
    cur = None
    for line in open(fn):
        if line.startswith('=='): cur = L if 'LEFT' in line else R; continue
        f, n, *rest = line.split(); m = rest[0]; toks = rest[1:]
        out = []
        for t in toks:
            if re.match(r'^(S|DEF|PL)\+?$', t):
                if not out or out[-1] != 'X*': out.append('X*')
            else: out.append(t)
        cur[(m, ' '.join(out))] += int(n)
    return L, R
if __name__ == '__main__':
    AL, AR = collections.Counter(), collections.Counter()
    for fn in sys.argv[1:]:
        L, R = load(fn); AL.update(L); AR.update(R)
    print('LEFT', len(AL)); 
    for k, v in sorted(AL.items(), key=lambda x: -x[1]): print('  ', v, k[0], '|', k[1])
    print('RIGHT', len(AR))
    for k, v in sorted(AR.items(), key=lambda x: -x[1]): print('  ', v, k[0], '|', k[1])
