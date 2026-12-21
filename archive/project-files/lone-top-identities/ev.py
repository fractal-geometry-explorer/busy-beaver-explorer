# event log of a round in terms of E = y + S(n), y = M(n) - v, S(n) = sum_{j=2..n} 4^j
import sys; sys.path.insert(0,'.')
from rc import *
def S(n): return sum(4**j for j in range(2,n+1))
def E(v,n): return M(n)-v+S(n)
def derive_log(W):
    """same as round_check.derive, plus log of (kind, n_before, y_before, n_after, y_after, info)"""
    st = dict(ks=[], T=70, v=5712, n=6); log=[]
    def L(kind, info=None, before=None): log.append((kind, before, (st['n'], M(st['n'])-st['v']), info))
    def inc(k):
        b=(st['n'],M(st['n'])-st['v']); req(cap(st['v'] + k, st['n']), 'inc cap'); st['T'] += 2 * k; st['v'] += k; L('inc',k,b)
    def over(c, I):
        b=(st['n'],M(st['n'])-st['v'])
        n = st['n']; a = n - 2
        req(a >= 0, 'overflow at n < 2'); req(3 * (st['v'] + c) == 2 * 4**(a + 3) - 5, 'overflow max')
        req(2 * a + 9 <= I <= 4**(a + 2), 'overflow I'); req((3 * I - 5 - 4**(a + 2)) % 3 == 0, 'overflow v')
        blk=st['T'] + 2 * c - (4 * a + 7)
        st['ks'] = [blk] + st['ks']; st['T'] = 4 * a + 1 + 2 * I
        st['v'] = (3 * I - 5 - 4**(a + 2)) // 3; st['n'] = a + 1; L('over',(c,I,blk),b)
    def zeros(I, zz):
        while True:
            v, n = st['v'], st['n']; c = M(n) - v
            if I <= c: inc(I); return None
            if zz >= 2 * c + Z2(n) + 8: L('END',(c,zz)); return (c, zz - (2 * c + Z2(n) + 8))
            req(n >= 2, 'overflow at n = 1')
            J = min(I - c, 4**n); over(c, J); I -= c + J
            if I == 0: return None
    i = 0; carry = 6; odd = False
    while True:
        Z = W[i][1] - carry if i < len(W) else None
        carry = 0
        if Z is not None and W[i:i + 4] == TAIL:
            b=(st['n'],M(st['n'])-st['v'])
            req(not odd, 'odd marker before the tail')
            req(st['v'] % 4 == 0, 'tail mod 4'); req(cap(st['v'] + 3, st['n']), 'tail cap')
            st['T'] += 29; st['v'] = 64 * (st['v'] + 3) + 16; st['n'] += 3; L('tail',i,b)
            i += 4; carry = 6; continue
        zz = Z if Z is not None else 2 * (M(st['n'] + 1) + 8) + Z2(st['n'] + 1) + 20
        if odd:
            b=(st['n'],M(st['n'])-st['v'])
            v, n = st['v'], st['n']; K = min(zz // 2, M(n + 1) - 4 * (v - 2))
            req(n >= 1, 'odd n'); req(cap(v, n), 'odd cap'); req(NDv(v, n), 'odd degenerate')
            req(2 * n + 5 <= K, 'odd K'); req(cap(4 * (v - 2) + K, n + 1), 'odd cap2')
            st['T'] += 11 + 2 * K; st['v'] = 4 * (v - 2) + K; st['n'] = n + 1; L('odd',K,b)
            odd = False; zz -= 2 * K
        L('gap',(i,zz))
        r = zeros(zz // 2, zz)
        if r: return log
        if zz % 2: odd = True; i += 2; carry = 4; continue
        b=(st['n'],M(st['n'])-st['v'])
        req(cap(st['v'], st['n']), 'even cap'); st['T'] += 6; st['v'] *= 4; st['n'] += 1; L('even',i,b)
        i += 2
if __name__=='__main__':
    Ws=rounds(int(sys.argv[1]))
    for k in map(int,sys.argv[2:]):
        print('=== round',k)
        for kind,b,a,info in derive_log(Ws[k-1]):
            if kind=='gap': continue
            Eb=E(M(b[0])-b[1],b[0]) if b else None
            print(kind,'n,y before',b,'after',a,'E before',Eb,'E after',E(M(a[0])-a[1],a[0]),info)
