import sys, random, collections
sys.path.insert(0, '/home/user/work/port')
import survey as S

def parse(body):
    r = (len(body) - 1) % 5
    suf = body[len(body) - r:] if r else ''
    ws = body[1:len(body) - r]
    ok = all(ws[k:k+5] in ('00000', '00001') for k in range(0, len(ws), 5))
    return suf, len(ws) // 5, ok

random.seed(2)
trans = collections.Counter(); ex = {}
L = 40
for t in range(int(sys.argv[1]) if __name__ == "__main__" else 0):
    N = (1 << L) | random.getrandbits(L)
    v = S.trace(N, L + 1)
    st = ('', '0110101'); W = L; seq = []
    for x in v:
        if x[0] == 'clean':
            suf, w, ok = parse(x[2])
            if not ok: seq.append('BAD'); continue
            consumed = bin(N)[2:][::-1][L - W: L - w] if False else W - w
            low = (N >> (L - W)) & ((1 << (W - w)) - 1) if W > w else 0
            digs = format(low, '0%db' % (W - w)) if W > w else ''
            key = (st[0], st[1][-2:], digs, '->', suf, x[1][-2:])
            trans[key] += 1
            st = (suf, x[1]); W = w
        elif x[0] == 'phase':
            pass
        elif x[0] == 'END':
            trans[(st[0], st[1][-2:], 'END')] += 1
if __name__ == "__main__":
  for k, c in sorted(trans.items(), key=lambda kv: -kv[1])[:80]:
    print(c, k)
