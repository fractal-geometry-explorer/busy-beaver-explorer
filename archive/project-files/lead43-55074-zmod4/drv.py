import sys
T={('A',0):(1,1,'B'),('A',1):(1,1,'A'),('B',0):(1,-1,'C'),('B',1):(0,1,'B'),('C',0):(1,-1,'D'),('C',1):(0,-1,'B'),
('D',0):(1,1,'A'),('D',1):(0,-1,'E'),('E',1):(1,-1,'F'),('F',0):(1,-1,'B'),('F',1):(0,-1,'A')}
PAD=64
def bwalk(l,u,q):
    tape=list(reversed(l+[0]*PAD))+u; h=len(l)+PAD; n=0
    while h<len(tape):
        s=tape[h]
        if (q,s) not in T: return None
        w,m,q=T[(q,s)]; tape[h]=w; h+=m; n+=1
        if h<0: return None
    return n,list(reversed(tape)),q
def trim(l):
    while l and l[-1]==0: l=l[:-1]
    return l
def drive(pos,stats):
    f=0
    while f<100000:
        f+=1
        if pos[0]=='k1':
            _,l,u,q,c=pos
            r=bwalk(l,u,q)
            if r is None: return None
            n,l2,s=r; l2=trim(l2); stats['k1']+=1; stats['n']+=n
            if s=='B': return l2,c
            if s=='A': pos=('k2',l2,c)
            else: stats['bad']=s; return None
        else:
            _,l,c=pos
            while l and l[0]==1: l=l[1:]; c+=1
            if c<6: return None
            e=c%2; h=c//2
            pos=('k1',[1]*e+l,[1,1,0],'F',2*h-1); stats['k2']+=1
def phase(P,z,stats):
    r3=z%4==3
    W=[0,1,1,0] if r3 else [1,1,0,1,1,0]; q='B' if r3 else 'D'
    res=drive(('k1',P[1:],[P[0]]+W,q,19),stats)
    if res is None: return None
    l,c=res; t=0
    while l and l[0]==0: l=l[1:]; t+=1
    k=(z-11)//4 if r3 else (z-13)//4
    return trim(l), 6*k+c+t, c+t-19
P=[1]*14; z=11
N=int(sys.argv[1]); mxk1=0; bon={}
for i in range(N):
    st={'k1':0,'k2':0,'n':0}
    r3=z%4
    r=phase(P,z,st)
    if r is None: print('fail',i,st); break
    P,z,b=r; mxk1=max(mxk1,st['k1'])
    if b: bon[i]=b
    if len(sys.argv)>2: print(i,r3,b,len(P),st)
print('phases',i+1,'len P',len(P),'digits z',len(str(z)),'max k1 moves',mxk1,'bonuses',bon)
