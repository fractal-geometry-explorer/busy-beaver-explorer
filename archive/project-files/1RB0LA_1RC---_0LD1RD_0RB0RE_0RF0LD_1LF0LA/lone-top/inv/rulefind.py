exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
def rlg(n,f): return [1]*n+[0]+[1]*f+[0]
def erg(n,f): return [0]*(f+1)+[1,1,1]+[0]*(n-2)+[1,1,1]
def erpg(n,f): return [0]*(f-2)+[1,1,1]+[0]*(n-2)+[1,1,1]
def btg(n,f): return [1,1]+[0]*(f-2)+[1,1,1]+[0]*(n-2)
def decg(n,f): return [1]*(n-1)+[0]+[1]*f+[0,1]
DEEPS=[[1,0,1,1,1,0,1]+[1,1,0,0]+[1]*6, [1,1,0,1,1,0,1,1,0,1,1,1,0,1]+[1,1,0,0]+[1]*6]
TAILS=[[0,1,1,1,0,0,0]+[1]*10+[0]*20, [1,1,1,1,1,1,1,1,1,1,1,1,1]+[0]*20, [0,1,1,1,1,1,1,0,1,1,1,0,0]+[0]*20]
def one(Lc,Rc,DEEP,TAIL,maxs=20000):
    L=Lc+DEEP; R=Rc+TAIL+[0]*40; q='C'
    for s in range(maxs):
        if len(L)==len(DEEP)+1 and q=='A' and L[1:]==DEEP:
            # left exit: rest must end with TAIL
            k=len(R)-40-len(TAIL)
            return ('left',tuple(R[:k]),tuple(R[k:k+len(TAIL)])==tuple(TAIL))
        if q=='C' and len(R)==len(TAIL)+42 and R[:2]==[1,1] and L[len(L)-len(DEEP):]==DEEP:
            return ('right',tuple(L[:len(L)-len(DEEP)]))
        if len(L)<len(DEEP)+1: return ('deep',)
        if len(R)<len(TAIL)+42: return ('tail',)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else: R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def rule(Lc,Rc):
    outs=set()
    for D in DEEPS:
        for T in TAILS: outs.add(one(Lc,Rc,D,T))
    return outs
STDN={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
def nm(p): return STDN.get(p,str(p))
def parse_left(rest):
    # rest after head: [0] + Er(a) + Er'(b)... ; return list of digits
    rest=list(rest)
    if not rest or rest[0]!=0: return None
    out=[]; i=1; first=True
    while i<len(rest):
        found=None
        for n in range(2,8):
            for f in range(2,8):
                c=erg(n,f) if first else erpg(n,f)
                if rest[i:i+len(c)]==c and (found is None or len(c)>len(found[1])): found=((n,f),c)
        if not found: break
        out.append(found[0]); i+=len(found[1]); first=False
    return out, rest[i:]
def parse_right(X):
    # X near-first list replacing dec prev + bt...; try to read as dec(a) ++ dec(b) ... near-first plus glue
    X=list(X); out=[]; i=0
    while i<len(X):
        found=None
        for n in range(2,8):
            for f in range(2,8):
                c=decg(n,f)
                if X[i:i+len(c)]==c: found=((n,f),c)
        if not found: break
        out.append(found[0]); i+=len(found[1])
    return out, X[i:]
if __name__=='__main__':
    PREV=[(3,2),(2,2),(3,3),(2,3),'TL']
    INS=[(2,2),(2,3),(3,2),(3,3),(3,4),(2,4),(4,2),(4,3),(4,4),(5,2),(5,3),(5,4),(6,4)]
    for p in PREV:
        Lc=[1,1,0,0] if p=='TL' else decg(*p)
        for x in INS:
            o=rule(Lc,btg(*x)+[1]+[1,1])
            if len(o)!=1: print(nm(p) if p!='TL' else 'TL',nm(x),'UNSTABLE',o); continue
            o=o.pop()
            if o[0]=='right': print(nm(p) if p!='TL' else 'TL',nm(x),'right',parse_right(o[1]))
            elif o[0]=='left': print(nm(p) if p!='TL' else 'TL',nm(x),'left',parse_left(o[1]),'tailok',o[2])
            else: print(nm(p) if p!='TL' else 'TL',nm(x),o)
