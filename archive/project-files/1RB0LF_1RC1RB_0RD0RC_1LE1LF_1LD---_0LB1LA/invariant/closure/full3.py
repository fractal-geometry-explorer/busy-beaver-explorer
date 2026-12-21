import sys,itertools
sys.path.insert(0,'/tmp/inv/cl')
import ng2, gfp
from ng2 import D3
from full2 import run
ng2.DIRECTZERO=True; gfp.BIGONLY=False
def jdfa(okeb, emin, minlen=0):
    """word read right-to-left: trailing zeros e, then last one-run b, then rest.
    no lone 1 anywhere; accept iff okeb(e,b) (e exact below emin+8 then mod-4 class, b exact<=5 then mod 4 class >=2), length>=minlen."""
    LC=minlen
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A'); s0=get(('Z',0,0))
    L=lambda l:min(l+1,LC)
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        if s[0]=='Z':
            _,n,l=s
            nn = n+1 if n<emin+8 else n+1-4
            row=[get(('Z',nn,L(l))), get(('B',n,1,L(l))), dead]
        elif s[0]=='B':
            _,n,c,l=s
            ok = c>=2 and okeb(n,c)
            nc = c+1 if c<5 else c+1-4
            row=[get(('M',L(l))) if ok else dead, get(('B',n,nc,L(l))), acc if ok and l>=LC else dead]
        elif s[0]=='M':
            l=s[1]
            row=[get(('M',L(l))), get(('O',1,L(l))), acc if l>=LC else dead]
        else:
            _,c,l=s
            row=[get(('M',L(l))) if c>=2 else dead, get(('O',2,L(l))), acc if c>=2 and l>=LC else dead]
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
def base(R,emin):
    return lambda e,b: e>=emin and e%4 in R
def coupled(R,emin,rule):
    return lambda e,b: e>=emin and e%4 in R and rule(e,b)
if __name__=="__main__":
    v=sys.argv[1]; ml=int(sys.argv[2]) if len(sys.argv)>2 else 0
    r2 = lambda e,b: (e%4!=3) or (b%4==2)
    variants={
     'base': (base({2,3},2), base({3,0},3)),
     'c2':   (base({2,3},2), coupled({3,0},3,r2)),
     'c12':  (coupled({2,3},2,r2), coupled({3,0},3,r2)),
    }
    a,b=variants[v]
    J={1:jdfa(a,2,ml),2:jdfa(b,3,ml)}
    run(J,f"{v} minlen={ml}")
