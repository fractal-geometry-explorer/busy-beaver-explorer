"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the sweep rule on unit sizes, as it is proved in lean/SweepRule.lean.

A tape is a list of units (m, u): the text (10)^u and an end mark m, `I` (boundary), `S`, `T` (T S S) or `E` (right
end).  A unit u becomes u + g(right mark) - g(left mark).  Run as a script it compares this with sweep_rule.py.
"""
import sweep_rule as S

G=dict(P6=3,Q=3,R=2,P3=1,F=0); K=dict(P6='I',Q='I',R='I',P3='S',F='S')
def P(u,us,lim):
    if len(us)>=2 and us[0]%3==0 and us[0]>=3: return 'P6'
    return 'P3' if u>=lim else None
def nxt(z,u,us):
    r=u%3
    if z=='P3' and r==2: return P(u,us,2)
    if z=='P6' and r==0 and u>=3: return 'Q'
    if z in ('Q','R') and r==2: return 'R'
    if z in 'QR' and r==0 and u>=3: return P(u,us,3)
    if z=='F' and r==0 and u>=3: return 'R'
    if z=='S' and r==0 and u>=3: return 'R'
    if z in 'ST' and r==1 and u>=4: return P(u,us,4)
    if z=='E' and r==2: return 'F'
LEFT={('P3',1):2,('P3',2):0,('P3',0):1,('Q',1):1,('Q',2):2,('Q',0):0,('R',2):2,('R',1):1,('R',0):0,('S',2):1,('S',0):2,('S',1):0,('T',2):1,('T',0):2,('T',1):0}
def back(z,us,m,g,acc):
    while len(us)>1:
        u,us=us[0],us[1:]
        z2=nxt(z,u,us)
        if z2 is None or u+g<G[z2]: return None
        acc=[(m,u+g-G[z2])]+acc; z,m,g=z2,K[z2],G[z2]
    u=us[0]; e=LEFT.get((z,u%3))
    if e is None or u<3: return None
    return [(m,u+e+g)]+acc if e else ([('I',5),(m,u-3+g)]+acc if u>=4 or z in 'QR' else None)
def sub2(r): return None if not r or r[0][1]<2 else [(r[0][0],r[0][1]-2)]+r[1:]
def sweep(its):
    acc=[]
    for i,(m,u) in enumerate(its):
        r=its[i+1:]
        if m=='I': acc=[u]+acc; continue
        if m=='S':
            r=sub2(r)
            if r is None: return None
            return back('S',[u]+acc,'I',2,r) if u else (back('R',acc,'T',1,r) if acc else None)
        if m=='T':
            if not r: return None
            if u==1 and acc:
                if P(9,acc,0)=='P6': return back('P6',acc,'I',3,r)
                return back('P3',acc,'S',1,[(r[0][0],r[0][1]+2)]+r[1:])
            return back('T',[u]+acc,r[0][0],r[0][1]+2,r[1:])
        return back('E',[u]+acc,'E',2,[]) if not r else None
def conv(lo,a):
    out=[];p=lo;prev='L';i=0
    while i<len(a):
        x,k=a[i]
        # start of the unit text after previous mark
        b={'L':lo,'|':p+2,'S':p+1}[prev]
        if k=='|': out.append(('I',(x+1-b)//2)); assert (x+1-b)%2==0
        elif k=='S': out.append(('S',(x-b)//2)); assert (x-b)%2==0
        else:
            assert (x-b)%2==1
            if i==len(a)-1: out.append(('E',(x-b)//2))
            else: out.append(('T',(x-b)//2)); assert a[i+1:i+3]==[(x+1,'S'),(x+2,'S')]; i+=2
        x,k=a[i]; p,prev=x,k; i+=1
    return out
if __name__=='__main__':
    st=next((lo,a) for n,lo,a in S.machine(10**6) if n>=20000)
    it=conv(*st)
    for k in range(9000):
        st=S.sweep(*st); n=sweep(it)
        if n!=conv(*st): print(k,it[:12],n and n[:12],conv(*st)[:12]);break
        it=n
    else: print('9000 sweeps: unit form agrees')
