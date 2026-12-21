import sys, random, collections
sys.path.insert(0, '/home/user/work/port')
import vis14
def parse(L):
    r = len(L) % 3
    suf = L[len(L) - r:] if r else ''
    ws = L[:len(L) - r]
    words = [ws[k:k+3] for k in range(0, len(ws), 3)]
    if not all(w in ('000', '100') for w in words): return None
    return suf, ''.join('1' if w == '100' else '0' for w in words)
def census(T, Lb, b, seed=7):
    random.seed(seed)
    cnt = collections.Counter(); ex = {}
    for t in range(T):
        N = (1 << Lb) | random.getrandbits(Lb)
        top = ''.join('1' if (N >> i) & 1 else '0' for i in reversed(range(N.bit_length())))
        tr = vis14.trace(N, N.bit_length() + 2, 1, b)
        prev = ('start', 'b%d' % b, top)
        for x in tr:
            if x[0] == 'phase': continue
            if x[0] in ('END', 'HALT'):
                cnt[(prev[0], prev[1], 'END' if x[0] == 'END' else 'HALT')] += 1; break
            p = parse(x[1])
            if p is None: cnt[(prev[0], prev[1], 'BADPARSE')] += 1; ex.setdefault((prev[0], prev[1], 'BADPARSE'), (N, x[1][-20:])); break
            d = p[1]; pd = prev[2]
            k = 0
            while k < len(d) and k < len(pd) and d[k] == pd[k]: k += 1
            key = (prev[0], prev[1], pd[k:][::-1], '->', p[0], x[0], d[k:][::-1])
            cnt[key] += 1; ex.setdefault(key, N)
            prev = (p[0], x[0], d)
    return cnt, ex
if __name__ == '__main__':
    b = int(sys.argv[2])
    cnt, ex = census(int(sys.argv[1]), 20, b)
    agg = collections.Counter()
    for k, v in cnt.items():
        if len(k) == 3: agg[k] += v
        else: agg[(k[0], k[1], (k[2][:6] + ('..' if len(k[2]) > 6 else '')), k[4], k[5], k[6][:6])] += v
    for k, v in sorted(agg.items(), key=lambda kv: -kv[1])[:45]: print(v, k)
