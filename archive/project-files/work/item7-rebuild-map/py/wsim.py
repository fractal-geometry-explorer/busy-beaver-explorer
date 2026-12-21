import json, sys, random
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
TAB = json.load(open('/home/user/work/steps.json'))

def ev(a, r, s): return a['r'] * r + a['s'] * s + a['c']
def expand(lst, r, s): 
    out = []
    for b, a in lst: out += [b] * ev(a, r, s)
    return out
def val(bits): return sum(1 << i for i, b in enumerate(bits) if b)

def match(t, X, maxr):
    """r such that X starts with t['U0'] (and rest 1^(s+1)0 if needed); returns (r, s, consumed, newX) or None"""
    has_r = any(a['r'] for _, a in t['U0'])
    for r in (range(maxr) if has_r else [0]):
        p = expand(t['U0'], r, 0)
        if len(p) > len(X): break
        if X[:len(p)] != p: continue
        rest = X[len(p):]
        if t['rest'] == 'c':
            s = 0
            while s < len(rest) and rest[s]: s += 1
            if s == 0 or s >= len(rest): return None
            s -= 1  # rest = 1^(s+1) 0 ...
            newX = [False] * s + [True] + rest[s + 2:]
            return r, s, newX
        return r, 0, rest
    return None

def W(suf, h, X, lv, vv, trace=None):
    while True:
        if suf == []:
            return h, X, lv, vv
        r = step1(suf, h, X, lv, vv, trace)
        if not isinstance(r, tuple) or isinstance(r[0], str) or len(r) != 5: return r
        suf, h, X, lv, vv = r

def step1(suf, h, X, lv, vv, trace=None):
    if True:
        # ticks
        if suf[0] is False and suf in ([False], [False,False,False], [False,False,False,False], [False,False,False,True], [False,True]):
            if vv < 1: return 'tickfail'
            return [True] + suf[1:], h, X, lv, vv - 1
        cands = []
        for t in TAB:
            if t['suf0'] != suf or t['h0'] != h: continue
            if t['V0']:
                if (vv & 1) != int(t['V0'][0][0]): continue
            m = match(t, X, len(X) + 2)
            if m: cands.append((t, m))
        if len(cands) != 1:
            return ('nomatch' if not cands else 'ambig', suf, h, X[:12], [c[0]['name'] for c in cands])
        t, (r, s, newX) = cands[0]
        if t['V0']: l0, v0 = lv - 1, vv >> 1
        else: l0, v0 = lv, vv
        Q = (1 << (2 * r)) if t['bound'] and t['bound'][0] == 'pow' or t['A1'] or t['A0'] else 1
        Q = 1 << (2 * r)
        if t['bound']:
            bd = (1 << (2 * r + t['bound'][1])) if t['bound'][0] == 'pow' else t['bound'][1]
            if v0 < bd: return ('bound', t['name'], r)
        # val z + A1*Q + a1 = A*v0 + A0*Q + c0
        vz = t['A'] * v0 + t['A0'] * Q + t['c0'] - t['A1'] * Q - t['a1']
        lz = l0 + t['dlen']
        assert 0 <= vz < (1 << lz), (t['name'], vz, lz)
        blk = expand(t['V1'], r, s)
        lv = len(blk) + lz; vv = val(blk) + (vz << len(blk))
        if trace is not None: trace.append((t['name'], r, s, len(X) - len(newX)))
        return t['suf1'], t['h1'], newX, lv, vv

def start(h, n, N):
    """the start steps; N with sentinel, digits low first; V = 0 with n+1 digits"""
    X = [bool((N >> i) & 1) for i in range(N.bit_length())]
    if h == 1:
        s = 0
        while X[s]: s += 1
        X = [False] * s + [True] + X[s + 1:]
        return [False], 0, X, n, (1 << n) - 1
    if not X[0]:
        return [False, False, False, True], 1, X[1:], n + 1, ((1 << n) - 1) << 1
    s = 0
    while X[1 + s]: s += 1
    X = [False] * s + [True] + X[2 + s:]
    return [False, False, False, False], 1, X, n + 1, (1 << (n + 1)) - 1

def rebuild(h, n, N, trace=None):
    suf, h1, X, lv, vv = start(h, n, N)
    return W(suf, h1, X, lv, vv, trace)

if __name__ == '__main__':
    import map as MP
    random.seed(1); bad = 0; tot = 0; fails = {}
    for it in range(int(sys.argv[1])):
        B = int(sys.argv[2])
        N = (1 << (B - 1)) | random.getrandbits(B - 1); h = random.getrandbits(1)
        j, b, d = MP.walk(h, N)
        if j + d.bit_length() + 3 > B: continue
        n = B - 1 + random.getrandbits(1)
        r = rebuild(h, n, N)
        tot += 1
        c = (5 * j + 1) // 2
        exp = (b, n + c, (N >> j), (1 << (n + c)) - d)
        if not isinstance(r, tuple) or len(r) != 4 or isinstance(r[0], str):
            fails[str(r)[:80]] = fails.get(str(r)[:80], 0) + 1; bad += 1; continue
        got = (r[0], r[2], val(r[1]), r[3])
        if got != exp:
            bad += 1
            if bad < 5: print('differ', h, n, bin(N), got[:2], exp[:2], got[2] == exp[2], got[3] - exp[3])
    print(tot, bad, fails)
