from fractions import Fraction as Fr
import sys
sys.setrecursionlimit(100000)
LET=[('t','1010'),('F','010001001010'),('F','110001001010'),('F','010011001010'),('F','110011001010'),('E','010001010'),('E','110001010'),('E','010011010'),('E','110011010'),('a','01001010'),('a','11001010'),('d','01010'),('d','11010')]
def bump(b): return 7 if b else 0
def tokens(s):
    out=[];i=0
    while i<len(s):
        rest=s[i:]
        for k,w in LET:
            if rest.startswith(w):
                out.append((k,w,i)); i+=len(w); break
        else:
            out.append(('end',rest,i)); break
    return out
import os
QC=Fr(os.environ.get('QC','12')); QF=Fr(os.environ.get('QF','12'))
U0='100101'
CAPL=[('10'+'01010'*2)*i+U0 for i in range(60)]
CAPS={c:i for i,c in enumerate(CAPL)}
def capstr(i): return ('10'+'01010'*2)*i+U0
def numval(x):
    # return (level,n) if x is a Num, else None. x as string
    # strip digits from the front
    digs=[]
    while True:
        if x in ('1','0101','1101'): base=(0,{'1':3,'0101':4,'1101':5}[x]); break
        # cap?
        lv=CAPS.get(x)
        if lv is not None: base=(lv+1,1); break
        if len(x)>=5 and x[1:5]=='1010': digs.append(int(x[0])); x=x[5:]; continue
        return None
    lvl,n=base
    for b in reversed(digs): n=2*n+b
    return (lvl,n)
ENDP={'100101':3,'1':3,'0101':3,'1101':3,'11':3,'01001':3,'11001':3}
def endprice(x, afterT):
    # minimal price for terminal part x (string), or None
    best=None
    def upd(v):
        nonlocal best
        if v is not None and (best is None or v<best): best=v
    if x in ENDP: upd(Fr(ENDP[x]))
    if x=='1101': upd(Fr(3))
    # last5 (S i) = d1 d0 cap i -> price 6 ; FV: a1 cap i -> 59/4 ; FX bp last5 ; FY bp d0 last3
    for i in range(0,60):
        c=CAPL[i]
        if len(c)>len(x): break
        if x=='11010'+'01010'+c: upd(Fr(6))
        if x=='11001010'+c: upd(Fr(59,4))
        if x=='10'+('11010'+'01010'+c): upd(Fr(3))
        if x=='10'+'01010'+('11010'+c): upd(Fr(3))
        if x==c: upd(Fr(3))
    if x=='101101': upd(Fr(3))  # bp x5
    if x=='10'+'01010'+'1': upd(Fr(3))
    nv=numval(x)
    if nv and afterT and nv[1]>=6 and nv[1]%2==0: upd(Fr(7*(nv[1]-4)))
    return best
LASTNT=[0]
def price(s):
    tk=tokens(s)
    # DP from the right: we also allow stopping letter-parsing early and pricing the rest as end
    n=len(tk)
    memo={}
    LASTNT[0]=max([i for i,(k,w,_) in enumerate(tk) if k!='d' and k!='end']+[-1])
    def P(j, afterT, hasrelay_after):
        # price of suffix starting at token j; returns (price, has_relay)
        key=(j,afterT)
        if key in memo: return memo[key]
        start=tk[j][2]; rest=s[start:]
        best=None
        e=endprice(rest,afterT) if j>=LASTNT[0] else None
        if e is not None: best=(e,False)
        k,w,_=tk[j]
        if k!='end':
            sub=P(j+1, k=='t', False)
            if sub is not None:
                a,hr=sub
                if k=='t': v=(a/2,hr)
                elif k=='d': v=(4+bump(int(w[0]))+2*a,hr)
                elif k=='a': v=(Fr(21,2)+bump(int(w[0]))+a+(0 if hr else Fr(5,4)),True)
                elif k=='E': v=(QC+bump(int(w[0]))+2*bump(int(w[4]))+4*a,hr)
                elif k=='F': v=(QF+bump(int(w[0]))+2*bump(int(w[4]))+2*a,hr)
                if best is None or v[0]<best[0]: best=v
        memo[key]=best
        return best
    r=P(0,True,False)
    return r
if __name__=='__main__':
    mx=0
    for line in open(sys.argv[1]):
        k,n,s=line.split()
        assert s.startswith('10101010')
        r=price(s[8:])
        p=None if r is None else r[0]
        if p is None or p>mx or int(k)%int(sys.argv[2])==0:
            print(k, None if p is None else float(p)); 
            if p is not None: mx=max(mx,p)
