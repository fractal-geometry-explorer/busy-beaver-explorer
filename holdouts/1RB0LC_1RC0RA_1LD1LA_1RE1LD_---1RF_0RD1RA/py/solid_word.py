"""solid_word.py: enter every small block word on its last cell in A (blank tape on its left) and check that the
head comes back in D or E only after reaching the left end, leaving 1^(2a) 0 (1^even 0)* [1].  No arguments."""
import itertools, collections
T = {('A',0):(1,1,'B'),('A',1):(0,-1,'C'),('B',0):(1,1,'C'),('B',1):(0,1,'A'),('C',0):(1,-1,'D'),('C',1):(1,-1,'A'),
     ('D',0):(1,1,'E'),('D',1):(1,-1,'D'),('E',1):(1,1,'F'),('F',0):(0,1,'D'),('F',1):(1,1,'A')}
def enter(blocks, s):
    w = []
    for b in blocks: w += [1]*b + [0]
    w.pop(); n = len(w); off = 4*n + 50
    t = [0]*off + w; h = len(t)-1; lo = h
    for step in range(2000000):
        if h >= len(t): return s, t, lo, off
        k = (s, t[h])
        if k not in T: return 'HALT', t, lo, off
        wv, d, s = T[k]; t[h] = wv; h += d; lo = min(lo, h)
    return 'LONG', t, lo, off
import re
P = collections.Counter(); bad2 = 0
for nb in range(1, 6):
    for bl in itertools.product(range(1, 8), repeat=nb):
        s, t, lo, off = enter(list(bl), 'A')
        if s not in 'DE': continue
        st = ''.join(map(str, t)).lstrip('0')
        mt = re.fullmatch(r'(1+)0((?:(?:11)+0)*)' + ('1' if s == 'E' else ''), st)
        if not mt or lo >= off: bad2 += 1; print('shape', s, bl, st); continue
        P[s, len(mt.group(1)) % 2] += 1
print('parity of the solid block:', dict(P), 'shape failures', bad2)
