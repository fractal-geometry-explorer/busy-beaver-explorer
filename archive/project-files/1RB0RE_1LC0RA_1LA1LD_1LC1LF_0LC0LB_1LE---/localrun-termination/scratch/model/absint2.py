"""absint with content-end growth e.  Key (q,t,lc,yc), yc in {'E'(empty),0,1,2,3}; '*' = any of them.
Output elements: 'HALT' or (q', lc', yc', e).  We keep, per (q',lc',yc'), the max e (an upper bound)."""
TOP=7; YT=3; ECAP=12
def lc(n): return min(max(n,0),TOP)
def Lset(l,d):
    if l<TOP: return {lc(l+d)}
    return {lc(v) for v in range(TOP+d, TOP+d+TOP+3)}
def Yfrom(l,d):
    """classes of the pushed block l+d"""
    if l<TOP: return {min(max(l+d,0),YT)}
    return {min(v,YT) for v in range(TOP+d, TOP+d+6)}
def ys(yc): return ['E',0,1,2,3] if yc=='*' else [yc]
TABLE={}; PEND=set()
def want(k):
    if k not in TABLE: TABLE[k]={}; PEND.add(k)
    return TABLE[k]
def add(out,r,e):
    if r=='HALT': out['HALT']=0; return
    if e>ECAP: e=ECAP
    out[r]=max(out.get(r,-99),e)
def step(q,t,l,yc):
    out={}
    if q=='F' or (q=='D' and t==2): return {'HALT':0}
    if q=='C':
        for l2 in Lset(l,2 if t==1 else 3): add(out,('C' if t==1 else 'E',l2,yc),0)
        return out
    if q=='D':
        for l2 in Lset(l,2): add(out,('E',l2,yc),0)
        return out
    if q=='E' and t==1:
        for y in Yfrom(l,-1): add(out,('C',2,y),0)
        return out
    if q=='E' and t==2 and l>=7: add(out,('D',3,1),0); return out
    if q=='A' and t==1 and l>=2:
        for y in Yfrom(l,-2): add(out,('A',3,y),0)
        return out
    if q=='A' and t==2:
        if l==1: add(out,('A',3,0),0); return out
        for y in Yfrom(l,-2): add(out,('C',4,y),0)
        return out
    if q=='B' and t==1 and l>=6: add(out,('D',3,1),0); return out
    if q=='B' and t==2 and l>=3: add(out,('A',3,1),0); return out
    if q=='B' and t==2 and l==0:
        for y in ys(yc):
            if y=='E': add(out,('C',4,'*'),1)   # empty: C,4 and one more cell
            else:
                for l2 in ([4+y] if y<YT else range(4+YT,4+YT+4)): add(out,('C',lc(l2),'*'),0)
        return out
    if q=='B' and ((t==2 and l in (1,2)) or (t==1 and l==2)):
        tt = l if t==2 else 1
        for y in ys(yc):
            extra = 1 if y=='E' else 0
            inner = want(('B',2,0,'E')) if y=='E' else want(('B',2,0,'*')) if y==0 else (want(('B',2,y,'*')) if y<YT else {('A',3,1):0})
            for r,e1 in list(inner.items()):
                for r2,e2 in chain(r,tt).items(): add(out,r2,e1+e2+extra)
        return out
    if q=='E' and t==2 and l==5:
        for r,e1 in list(want(('B',2,1,'*')).items()):
            for r2,e2 in chain(r,1).items():
                for r3,e3 in glueA(r2,0).items():
                    for r4,e4 in glueCD(r3).items(): add(out,r4,e1+e2+e3+e4)
        return out
    out[('?',q,t,l,yc)]=0; return out
def chain(r,t):
    if r=='HALT' or r[0]=='?': return {r:0}
    q,l,y=r
    return want((q,t,l,y))
def glueCD(r):
    if r=='HALT' or r[0]=='?': return {r:0}
    q,l,y=r; out={}
    if q=='C':
        for l2 in Lset(l,1): add(out,('D',l2,y),0)
    elif q=='D':
        for l2 in Lset(l,1): add(out,('F',l2,y),0)
    else: out[('?','glueCD',q)]=0
    return out
def glueA(r,_):
    if r=='HALT' or r[0]=='?': return {r:0}
    q,l,y=r; out={}
    if q=='C':
        for l2 in Lset(l,1): add(out,('D',l2,y),0)
    elif q=='D':
        for l2 in Lset(l,1): add(out,('F',l2,y),0)
    elif q=='E':
        for y2 in Yfrom(l,-1): add(out,('B',1,y2),0)
    elif q=='A':
        if l>=2:
            for y2 in Yfrom(l,-2): add(out,('C',2,y2),0)
        else: add(out,('A',2,y),0)
    elif q=='F': out['HALT']=0
    else: out[('?','glueA',q)]=0
    return out
def solve(root):
    want(root); it=0
    while True:
        it+=1; changed=False; PEND.clear()
        for k in list(TABLE):
            new=step(*k); cur=TABLE[k]
            for r,e in new.items():
                if r not in cur or e>cur[r]: cur[r]=max(cur.get(r,-99),e); changed=True
        if not changed and not PEND: return it
        if it>500: return it
if __name__=='__main__':
    it=solve(('B',2,2,'*'))
    print('iterations',it,'keys',len(TABLE))
    for k in sorted(TABLE,key=str):
        mx=max([e for r,e in TABLE[k].items() if r!='HALT'] or [None])
        print(k,'max e',mx, 'E5 e', [e for r,e in TABLE[k].items() if r!='HALT' and r[0]=='E' and r[1]==5])
    print('unhandled',[k for k,v in TABLE.items() if any(r!='HALT' and r[0]=='?' for r in v)])
