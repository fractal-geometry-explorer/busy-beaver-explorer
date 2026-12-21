"""Stage 1: G with stretches of odd groups as letter words (s=1, c=0); a sweep over a stretch is a running XOR."""
from load import *
from endlaws import law, ones
import sys, collections

def to_letters(sea):
    z=[]
    for m,_ in sea: z += [1]+[0]*((m-1)//2)
    return z
def to_tokens(z):
    out=[]; 
    assert not z or z[0]==1
    for b in z:
        if b: out.append(1)
        else: out[-1]+=2
    return tuple((m,3) for m in out)
def pxor(z,c=0):
    o=[]
    for b in z: c^=b; o.append(c)
    return o

class LG:
    def __init__(self,M): self.M=M; self.memo={}
    def G(self,t):
        t=tuple(t)
        r=self.memo.get(t)
        if r is None: r=self.memo[t]=self._G(t)
        return r
    def _G(self,t):
        i=0
        while i<len(t) and regular(t[i]): i+=1
        z=to_letters(t[:i]); rest=t[i:]
        if not rest: raise ValueError('no end')
        if len(rest)==1 and rest[0][1]==END and i<=1:
            # the exact end cases of endlaws.by_laws
            if i==0:
                m=rest[0][0]
                return ones((m-1)//2)+((2,3),(2,END)) if m%2 else ones(m//2)+((2,END),)
            (a,_),(m,_)=t
            return ones((a-1)//2)+((m+2,3),(2,END))
        if not z:
            r=law(self,(rest[0],),rest[1:])
            if r is None: return self.M.G(t)       # uncovered (even touching): machine
            return r[1]
        px=pxor(z)
        if sum(z)%2==0:
            if len(rest)==1:   # pairs then the last group alone
                return to_tokens(px)+self.G(rest)
            return to_tokens(px)+self.G(rest)
        # odd number of groups: the last one pairs with rest[0]; pxor ends with s^(k+1); drop the final s
        head=to_tokens(px[:-1]) if len(px)>1 else ()
        if len(rest)==1:          # a m$ : 1^((a-1)/2), m+2, 2$
            m=rest[0][0]; return head+((m+2,3),(2,END))
        r=law(self,((1,3),rest[0]),rest[1:])
        if r is None: return self.M.G(t)
        return head+r[1][0:] if True else None

if __name__=='__main__':
    MI=int(sys.argv[1]); M=FastModel(MACHINES[MI]); L=LG(M)
    seen=pickle.load(open('seen3_1M.pkl' if MI==3 else 'seen1000000.pkl','rb'))
    c=collections.Counter(); bad=[]
    for n,t in enumerate(seen):
        if n>=int(sys.argv[2]): break
        try: g=L.G(t)
        except Exception as e: c['err '+str(e)[:40]]+=1; continue
        ok=g==M.G(t); c[ok]+=1
        if not ok and len(bad)<5: bad.append((fmt(t),fmt(g),fmt(M.G(t))))
        if len(L.memo)>2000000: L.memo.clear()
    print(c); print(*bad,sep='\n')
