import sys,random; MYA=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/istar2.py').read())
Pt=[{'0110':'a','0010':'b','1100':'D'}[P[i:i+4]] for i in range(0,160,4)]
def ev(ts):
    w=0; out=[]
    for t in ts: out.append(w); w+= -1 if t=='D' else 1
    return out
def gen(L,pD):
    F=[]; w=-8
    while len(F)<L or w!=0:
        t='D' if (w>=1 or random.random()<pD) else random.choice('ab')
        F.append(t); w+= -1 if t=='D' else 1
        if len(F)>4*L: return None
    return F if w==0 else None
random.seed(int(MYA[1]))
for _ in range(int(MYA[2])):
    F=None
    while F is None: F=gen(random.randint(15,60),random.choice([0.4,0.5]))
    I=random.choice(['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb'])
    old=Pt+F+list(I); new=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I)))
    n0=40; n1=40+len(F)
    conv=[k-n0 for k in range(n0,len(old)) if old[k]!='D' and new[k]=='D']
    eo,en=ev(old),ev(new)
    print('f',''.join(F)); print('  conv idx (rel f start):',conv)
    print('  e_old f:',eo[n0:n1]); print('  e_new f:',en[n0:n1]); print('  e_new I region:',en[n1:n1+17], 'I old',I)
