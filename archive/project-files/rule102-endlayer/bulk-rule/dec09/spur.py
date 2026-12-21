import pickle,sys,collections
ARG=sys.argv[1:]; sys.argv=['x','0']+ARG
sys.path.insert(0,'/home/user/w')
from sea import fmt,S,X,regular
from cl import C as CL, END
R=pickle.load(open(ARG[0] if ARG else 'k4r12.pkl','rb'))
seen=pickle.load(open('/home/user/w/seen3_1M.pkl','rb'))
def sk_real(t):
    out=[]
    for x in t[:-4]:
        if x[1]==3 and x[0]%2==1:
            if not out or out[-1]!='S': out.append('S')
        else: out.append(CL(x))
    return tuple(out)
def acl(x):
    if x in (S,X): return 'S'
    m,s=x
    if s==3 and (m in (1,3,'B1','B3')): return 'S'
    if s==END: return '$'
    if s==3: return 'e2' if m in (2,'B2') else 'e0'
    return f'{m}_{s}' if isinstance(m,int) and m<=3 else (('O' if m in ('B1','B3') or (isinstance(m,int) and m%2) else 'E')+f'_{s}')
def sk_abs(w):
    out=[]
    for x in w[:-4]:
        c=acl(x)
        if c=='S':
            if not out or out[-1]!='S': out.append('S')
        else: out.append(c)
    return tuple(out)
real=set(sk_real(t) for t in seen)
print('real skeletons',len(real))
spur=[w for w in R if sk_abs(w) not in real]
print('abstract',len(R),'spurious',len(spur))
def depth(w):
    d=0
    while R[w] is not None: w=R[w]; d+=1
    return d
spur.sort(key=depth)
for w in spur[:6]:
    p=R[w]
    print(depth(w),' '.join(map(fmt,p)) if p else None,'  ->  ',' '.join(map(fmt,w)), sk_abs(w))
print('--- chains')
for w in spur[:3:2]:
    ch=[w]
    while R[ch[-1]] is not None: ch.append(R[ch[-1]])
    for u in ch[::-1][-7:]: print('   ',' '.join(map(fmt,u)), sk_abs(u) in real)
