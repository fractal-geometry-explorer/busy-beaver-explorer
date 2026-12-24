"""The nested counter model (lean/Nested.lean) in Python, checked against the machine.

  python3 nested.py check [N]     N random lists of items: one packet, model against cell-by-cell simulation
  python3 nested.py convert       a block of 999 words left of a used-up stock, with the real counter on its left
  python3 nested.py start         reads the start tape of the second counter (g2/start.txt) as a list of items
"""
import os,random,re,sys
PYDIR=HERE=os.path.dirname(os.path.abspath(__file__))
_argv=sys.argv; sys.argv=['nested_rules.py']
_src=open(os.path.join(HERE,'..','lean','nested_rules.py')).read().replace("\nmain2()\n","\n")
__file__=os.path.join(HERE,'..','lean','nested_rules.py'); exec(_src); sys.argv=_argv
find_inert(); MV=moves(); BOT=[r['B'] for r in MV]; USED=[r['used'] for r in MV]
EMIT={11:[('ink',0)],12:[('ink',0)],13:[('ink',0),('lev',0,1)],15:[('lev',0,1)]}
def nxt(l):
    """one packet; items nearest first: ('lev',d,n), ('ink',k), ('zone',b,m,x).  None: outside the model"""
    if not l or l[0][0]!='lev': return None
    _,d,n=l[0]; r=l[1:]
    if d<3: return [('lev',d+1,n+(2 if d==1 else 1))]+r
    new=[('lev',0,n+2)]
    if not r: return None
    if r[0][0]=='lev' and r[0][2]==0: return new+[('lev',1,0) if r[0][1]==0 else ('lev',2,1)]+r[1:] if r[0][1]<2 else None
    keep=[]
    if r[0][0]=='ink':
        if len(r)<2: return None
        if r[1][0]=='zone':
            _,b,m,x=r[1]
            if r[0][1]!=0 or b not in (12,13) or m<4: return None
            return new+EMIT[b]+[('zone',b+1,m-USED[b],x)]+r[2:]
        keep=[r[0]]; r=r[1:]
    elif r[0][0]=='zone':
        _,b,m,x=r[0]
        if m<4 or b in (12,13): return None
        if b: return new+EMIT.get(b,[])+[('zone',(b+1)%18,m-USED[b],x)]+r[1:]
        keep=[('zone',1,m-1,x)]; r=r[1:]
    if not r or r[0][0]!='lev' or r[0][2]==0: return None
    z=nxt([('lev',r[0][1],r[0][2]-1)]+r[1:])
    return None if z is None else new+keep+z
def enc(l):
    """cells left to right"""
    out=''
    for i in l:
        if i[0]=='lev': out=S[i[1]]+U*i[2]+out
        elif i[0]=='ink': out=cells(INERT[i[1]])+U+out
        else: out=cells(XS[i[3]])+W*i[2]+BOT[i[1]]+out
    return out
TT=[[(1,1,1),(1,-1,0)],[(1,1,2),(1,1,4)],[(1,1,3),(0,1,3)],[(1,-1,0),(1,1,2)],[(1,1,5),(0,-1,4)],[(1,1,0),None]]
def packet(left):
    """run `left E> 1000111110` until the head leaves on the right; the cells left of it, and its state"""
    t=[int(c) for c in left+'1000111110']; p=len(left); q=4
    while 0<=p<len(t): w_,d,q2=TT[q][t[p]]; t[p]=w_; p+=d; q=q2
    return ''.join(map(str,t)) if p==len(t) else None,'ABCDEF'[q]
def rand_list(rng):
    l=[]
    for _ in range(rng.randrange(1,5)):
        l.append(('lev',rng.choice([0,1,2,3,3,3,3,3]),rng.randrange(0,6)))
        x=rng.random()
        if x<.25: l.append(('ink',rng.randrange(len(INERT))))
        elif x<.6:
            b=rng.randrange(18)
            if b in (12,13): l.append(('ink',0))
            l.append(('zone',b,rng.randrange(4,9),rng.randrange(len(XS))))
    return l+[('lev',rng.randrange(3),rng.randrange(1,5))]
def check(N):
    rng=random.Random(1); ok=bad=out=0; kinds=set()
    while ok+bad<N:
        l=rand_list(rng); z=nxt(l)
        if z is None: out+=1; continue
        got,q=packet(enc(l)); good=(got==enc(z) and q=='D'); ok+=good; bad+=not good
        for i,a in enumerate(l[:-1]):
            if a[0]=='lev' and a[1]<3: break
            if a[0]!='lev': kinds.add(a[:2])
    print(f"{ok} lists agree, {bad} differ ({out} drawn lists are outside the model); inert strings and bottoms crossed or changed: {len(kinds)}")
def start():
    """reads the start tape of the second counter level by level: which levels, inert strings and stocks are items"""
    segs=re.split(r' ?u\^(\d{2,}) ?',open(os.path.join(PYDIR,'g2','start.txt')).read().strip())
    yes=0; no=[]
    for i in range(0,len(segs)-1,2):
        c=segs[i]; what=[]
        if 'w^' in c:
            x,m,c=re.match(r'(.*?) ?w\^(\d+) ?(.*)',c).groups(); c=cells(c); x=cells(x)
            kx=[k for k,t in enumerate(XS) if cells(t)==x]; what.append(('X',kx[0]) if kx else None)
            while c not in BOT:
                for d,t in enumerate(S):
                    n=0; y=c
                    while y.endswith(U): y=y[:-6]; n+=1
                    if y.endswith(t): c=y[:-len(t)]; what.append(('lev',d,n)); break
                else:
                    if c.endswith(cells(INERT[0])+U): c=c[:-len(cells(INERT[0])+U)]; what.append(('ink',0))
                    else: what.append(None); break
            else: what.append(('zone',BOT.index(c),int(m)))
        else:
            c=cells(c)
            for d,t in enumerate(S):
                if c.endswith(t): c=c[:-len(t)]; what.append(('lev',d,int(segs[i+1]))); break
            else: what.append(None)
            if c: k=[k for k,t in enumerate(INERT) if cells(t)+U==c]; what.append(('ink',k[0]) if k else None)
        good=None not in what; yes+=good
        if not good: no.append(i//2)
        print(i//2,what,'' if good else '<- not in the model')
    print(yes,'of',yes+len(no),'levels and stocks are items of the model; not:',no)
def convert():
    l=[('lev',1,999),('ink',INERT.index(next(t for t in INERT if t.startswith('a^4 u a 1^8 u^2 a 1^6 a 1^8 a^2 u 1^4'))) ),('lev',0,786421),('ink',0),('lev',3,196596),('lev',3,49148),('ink',0),('lev',1,12279),('lev',1,3069),('ink',0),('lev',2,760)]
    j=0; z=l
    while z and z[0][0]=='lev' and z[0][2]>=3: z=nxt([('lev',z[0][1],z[0][2]-3)]+z[1:]); j+=1
    print('steps of the conversion',j,'\nbefore',l,'\nafter ',z)
if __name__=='__main__':
    a=sys.argv[1:]
    if a[:1]==['check']: check(int(a[1]) if a[1:] else 2000)
    elif a[:1]==['convert']: convert()
    elif a[:1]==['start']: start()
