"""The endings of the phases as a calculation on the few numbers at the left: writes lean/EndTable.lean.
usage: python3 endings.py | diff - ../lean/EndTable.lean      (1 s)

What stands far to the right only counts passes: X is the pair (a, b) for a + b j passes of the head.  Entries: a number c;
('B', c) = 6 (2 j + 3) + c; ('L', u, p, q, c) = u y + 5 (p j + q i) + c; rows of words ('W', 'k'), ('W', 'c') and
('W', 'd', b), ('W', 'h', b) for 2 j, j (b = 0) or 2 i, i (b = 1) of them; ('F', b) = 5^(2 j + 2) or 5^(2 i + 2).
`step` is `stp` of lean/Endings.lean, which is proved there; this file only finds the rows."""


class Stuck(Exception):pass
def isn(x):return isinstance(x,int)
def isnum(x): return isn(x) or x[0] in 'BL'
def isW(x): return not isn(x) and x[0]=='W'
def isF(x): return not isn(x) and x[0]=='F'
def addn(a,k): return a+k if isn(a) else a[:-1]+(a[-1]+k,)
def grow(a,b,k):  # number + 5*(var b) + k
    if isn(a): a=('L',0,0,0,a)
    if a[0]!='L': raise Stuck('grow')
    return ('L',a[1],a[2]+(b==0),a[3]+(b==1),a[4]+k)
def norm(l):
    out=[]
    for a in reversed(l):
        if isW(a) or isF(a):
            v=6 if isW(a) else 5
            i=len(out)
            while i>0 and out[i-1]==v:i-=1
            out.insert(i,a)
        else: out.append(a)
    return out[::-1]
def bump(l,k,opn):
    if not l:
        if opn: raise Stuck('bump X')
        return [k]
    if isnum(l[0]): return [addn(l[0],k)]+l[1:]
    raise Stuck('bump token')
WD={b:(('W','d',b),('W','h',b)) for b in(0,1)}
def moves(a): return a!=0 if isn(a) else a[0]!='L' or a[-1]>=1
def light(p): return not p or (p[0]==6 and all(x in(4,6) or isW(x) for x in p))
def sw(l,p):
    """The words in front of l, put onto p."""
    m=0
    while m<len(l) and (l[m]==6 or isW(l[m])): m+=1
    return l[m:],l[:m][::-1]+p
def fives(l):
    i=0
    while i<len(l) and l[i]==5:i+=1
    return i,l[i:]
def dec(a):
    """One less, for a number of at least two."""
    return addn(a,-1) if isnum(a) and (a if isn(a) else a[-1])>=(1 if not isn(a) and a[0]=='B' else 2) else None
def loopA(l,p,X,e):
    if l[:2]!=[1,6]: return
    i,s=fives(l[2:])
    if not s or not isF(s[0]): return
    b=s[0][1]; l=[1,6]+[5]*i+s[1:]
    if p[:1]==[6]:
        r,x=sw(p,[])
        if len(r)>2 and r[:2]==[0,0] and (isn(r[2]) or r[2][0]=='L'):
            return 'A',l,[WD[b][1],6]+p[:len(x)]+[0,0,grow(r[2],b,5)]+r[3:],X
    if e and b==0 and light(p): return 'A',l,[WD[0][0],6,6]+p,(X[0]+1,X[1]+1)
def longA(l,p,X):
    if l[:1]!=[1] or not p or p[0]==0: return
    m=0
    while m<len(p) and moves(p[m]): m+=1
    if m==0: raise Stuck('A token')
    return 'A',[1]+p[:m][::-1]+l[1:],p[m:],X
def longC(l,p,X,e):
    if l[:1]==[5] and p[:1]==[4]:
        r,x=sw(l[1:],p[1:])
        if r and dec(r[0]): return 'C',[dec(r[0])]+r[1:],[4,6]+x,X
    if l[:1]==[6]:
        r,x=sw(l[1:],[]); i,s=fives(r)
        if s and isF(s[0]) and p:
            if isn(p[0]) or p[0][0]=='L':
                b=s[0][1]; return 'C',[6,6]+norm([WD[b][1]]+x)+[5]*i+s[1:],[grow(p[0],b,5)]+p[1:],X
        elif i>1:
            k=i//2
            if not p and not e or p and isnum(p[0]): return 'C',[6]*(k+1)+x+[5]*(i%2)+s,bump(p,5*k,e),X
        elif r and dec(r[0]) and (not p and not e or p and isnum(p[0])):
            return 'C',[dec(r[0])]+r[1:],[4]+x+[0,0]+bump(p,1,e),X
def step(q,l,p,X,o=False,e=True):
    """o: left goes on, e: right goes on (X)"""
    l=norm(l);p=norm(p)
    s=(loopA(l,p,X,e) or longA(l,p,X)) if q=='A' else longC(l,p,X,e) if q=='C' else None
    if s: return s
    if q=='A':
        if not p:
            if not e: return 'C',bump(l,1,o),[1],X
            if len(l)<2 or l[0]!=1: raise Stuck('X')
            t=l[1]
            if isn(t) and t>=2 or not isn(t) and (t[0]=='B' and t[1]>=1 or t[0]=='L' and t[4]>=2): return 'C',[addn(t,-1)]+l[2:],[4],(X[0]+1,X[1])
            raise Stuck('X top')
        a=p[0]
        if isn(a) and a>0: return 'A',[1]+bump(l,a-1,o),p[1:],X
        if isn(a):
            if len(p)<2:
                if e: raise Stuck('0X')
                return 'C',bump(l,1,o),[1],X
            b=p[1]
            if b==0: return 'C',bump(l,1,o),bump(p[2:],1,e),X
            if isnum(b):
                if not isn(b) and b[-1]<1: raise Stuck('0 num')
                return 'E',bump(l,1,o),[0,addn(b,-1)]+p[2:],X
            raise Stuck('0 token')
        if l and l[0]==1:
            if not isn(a) and a[0]=='L' and a[4]<1: raise Stuck('A num')
            return 'A',[1,a]+l[1:],p[1:],X
        raise Stuck('A token')
    m=l[0] if l else 0
    if not l and o: raise Stuck('left')
    r=l[1:]
    if q=='C':
        if isn(m):
            if m==0:return None
            if m==1:return 'E',r,bump(p,2,e),X
            if m==2:return 'C',r,bump(p,3,e),X
            if m==3:return 'E',bump(r,2,o),[0]+bump(p,1,e),X
            if m==4:return 'A',bump(r,1,o),[1]+bump(p,2,e),X
            if m==5:
                if r and isW(r[0]) and p and p[0]==4: return 'C',[5]+r[1:],[4,r[0]]+p[1:],X
                return 'E',bump(r,1,o),[0,0,0]+bump(p,2,e),X
            if m==6:
                if len(r)>1 and isW(r[0]) and isn(r[1]) and r[1]>=2: return 'C',[r[1]-1]+r[2:],[4,r[0],0,0]+bump(p,1,e),X
                return 'E',bump(r,1,o),[0]*5+bump(p,1,e),X
            return 'C',[m-6]+r,[4]+bump(p,1,e),X
        if m[0]=='B' and m[1]>=1: return 'C',[m[1]]+r,[4,('F',0)]+bump(p,1,e),X
        raise Stuck('C token')
    if isn(m):
        if m==0:return 'A',bump(r,1,o),p,X
        if m==1:return 'A',bump(r,1,o),bump(p,1,e),X
        if m==2:return 'E',bump(r,1,o),[0,0]+p,X
        return 'A',[m-2]+r,[1]+p,X
    if m[0] in 'BL' and m[-1]>=3: return 'A',[addn(m,-2)]+r,[1]+p,X
    raise Stuck('E token')
HOME=[0,0,0,6,4,5]
def run(X0,e=True,maxn=4000):
    q,l,p,X='E',[1],HOME+X0,(0,0)
    for i in range(maxn):
        try: s=step(q,l,p,X,False,e)
        except Stuck as x: return 'STUCK %s at %d: %s %s | %s X%s'%(x,i,q,l,p,X)
        if s is None:return 'HALT'
        q,l,p,X=s
        if q=='E' and l==[1] and p[:6]==HOME: return i+1,norm(p[6:]),X
    return 'long'
K=('W','k')
FR=[('rebuild',[])]+[(f'{sp}{i}',sp+[6]*i) for sp in([4],[4,4]) for i in range(3)]
def rowfor(sp,J,res,e=True,cmax=126):
    o='x'
    for c in range(12+res,cmax,12):
        for h in range(2,6):
            o=run(([6]*h+[K] if sp else [])+sp+[0,0,('B',c)]+J,e)
            if not isinstance(o,str): return c,h,o
            if not sp: break
    return o
def it(x):
    if isn(x): return f'.n {x}'
    if x[0]=='F': return '.F '+('true' if x[1] else 'false')
    if x[0]=='W': return '.W '+(f'.{x[1]}' if len(x)==2 else f'(.{x[1]} {"true" if x[2] else "false"})')
    return f'.{x[0]} '+' '.join(map(str,x[1:]))
def its(l): return '['+', '.join(map(it,l))+']'
def rows(J,e,cmax=126):
    """The 84 rows for the junk J: (h, q, list, a, b)."""
    out=[]
    for name,sp in FR:
        for r in range(12):
            o=rowfor(sp,J,r,e,cmax)
            if isinstance(o,str): raise SystemExit(f'no row for {J} {name} {r}: {o}')
            c,h,(st,l,(a,b))=o
            out.append((h if sp else 0,c//12,l,a,b))
    return out
def turn(o): return f'⟨{o[0]}, {o[1]}, {its(o[2])}, {o[3]}, {o[4]}⟩'
def lean(name,J,e,cmax=126):
    R=rows(J,e,cmax); Q=max(o[1] for o in R)+1
    return Q,f'def {name} : List Turn := [\n  '+',\n  '.join(map(turn,R))+']\n'

if __name__=='__main__':
    here=__file__.rsplit('/',1)[0] if '/' in __file__ else '.'
    A,B=(lean(n,J,True)[1] for n,J in(('plain',[]),('barrier',[6,10])))
    print(open(here+'/end_table.txt').read().replace('PLAIN',A).replace('BARRIER',B),end='')
