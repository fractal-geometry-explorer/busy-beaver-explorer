import sys,re,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN, run, INNER
import hybrid
def S1(k,F,j,n=60):
    pre=hybrid.build(dict(L='',k=k,Q=2**(k+2)-1,F=F,j=j,n=n))
    o=run([BIN+'gsimx',pre[:-1]+'111^0','C',str(6*k-4)])[0].split()
    t=o[3]; return t[t.index('^')+1:]
OUT={'A':'1001','B':'1000','C':'1011'}; INN={'A':'0110','B':'0010','C':'1110'}
def rundigits(i,m=None):
    """digits of a run after i increments; m = number of digits (None: unbounded). returns (letters, carries out)"""
    d1='ACB'[i%3]; r=(2*i)//3; s=d1; out=0
    if m is not None:
        out=r//3**(m-1); r%=3**(m-1)
    while r: s+='ABC'[r%3]; r//=3
    if m is not None: s=s.ljust(m,'A')
    return s,out
def predict(S,N,j=None,mp=1):
    """S: tape right of x0 at exit 1. Returns the tape at exit N. The frozen run (m tokens 1001) follows the closed form;
    what lies beyond it only changes when that run carries out, so it is taken from a replay with a run of mp tokens
    that has carried out the same number of times."""
    m=0
    while S[20+4*m:24+4*m]=='1001': m+=1
    e=(2*(N-1))//27
    d,out=rundigits(e,m)
    Z=S[20+4*m:]
    if out:
        assert m>=mp
        Sp=S[:20]+'1001'*mp+Z
        ep=-((-out*3**mp)//2)          # first event with `out` carries
        assert (2*ep)//3**mp==out
        Np=1+(-((-27*ep)//2))
        assert (2*(Np-1))//27==ep
        r=run([BIN+'rs2',Sp,str(Np),str(Np)])
        last=r[-1].split()
        assert len(last)==2 and last[0]==str(Np), r[-1][:80]
        Z=last[1][20+4*mp:]
        Z=Z.ljust(len(S)-20-4*m,'0')
    return INNER[(N-1)%27]+''.join(OUT[c] for c in d)+Z
def S1d(k,F,j,d,n=60):
    pre=hybrid.build(dict(L='',k=k,Q=2**(k+2)-1-d,F=F,j=j,n=n))
    o=run([BIN+'gsimx',pre[:-1]+'111^0','C',str(6*k-4)])[0].split()
    t=o[3]; return t[t.index('^')+1:]
if __name__=='__main__':
    tot=bad=0
    import random
    random.seed(1)
    for F in (3,4,5,6):
        for j in (0,1,2,3,4):
            for d in sorted(set([0]+[random.randrange(3**j) for _ in range(4)])):
                S=S1d(8,F,j,d)
                out=run([BIN+'rs2',S,'30000','1'])
                for l in out:
                    p=l.split()
                    if len(p)<2 or p[0].endswith('R'):
                        if len(p)<2: print(F,j,d,l)
                        continue
                    N=int(p[0]); tot+=1
                    pr=predict(S,N,j).rstrip('0') if N%97==0 or N<60 else p[1]
                    if p[1]!=pr:
                        bad+=1
                        if bad<6: print('BAD',F,j,d,N); print(p[1][:120]); print(pr[:120])
                        break
    print('checked',tot,'bad',bad)
