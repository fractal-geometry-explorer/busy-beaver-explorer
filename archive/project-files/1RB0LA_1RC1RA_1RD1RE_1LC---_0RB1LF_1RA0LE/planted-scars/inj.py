import sys, random
from charge_life import sym_step, Halt, Odd
from ex import cfg
random.seed(1)
N=int(float(sys.argv[1])); trials=int(sys.argv[2])
snaps=[]
c0=cfg
for n in range(N):
    if n%(N//trials)==0 and n>1000: snaps.append(c0)
    c0,_=sym_step(c0)
res={'closed':0,'danger':0,'halt':0,'timeout':0}
for s in snaps:
    typ,L,c,g,R=s
    idx=[i for i,(k,z) in enumerate(R) if z is not None and k%2==1 and k>=3]
    if not idx: continue
    i=random.choice(idx)
    k,z=R[i]
    R2=list(R); R2[i]=(1,z)
    x=(typ,list(L),c,g,R2)
    def has(x):
        t,L,c,g,R=x
        return any(k==1 and z is not None for (k,z) in R) or (t=='D' and c==2 and g is not None)
    out='timeout'
    for st in range(5_000_000):
        t_,L_,c_,g_,R_=x
        if t_=='S' and len(R_)>=2 and R_[0][1]==0 and R_[0][0]>=2 and R_[1][0]==1 and R_[1][1] is not None: out='danger'; print('DANGER pos',i,'of',len(R),'z',z,'after',st,'macro; charges', sum(1 for (kk,zz) in R if kk%2==0 or (zz is not None and zz%4==0)), sum(1 for b in L if b%4==0)); break
        try: x,_=sym_step(x)
        except Exception as e:
            out='danger' if 'SdefL' in str(type(e))+str(e) or isinstance(e,(Halt,Odd)) else 'halt'
            out='danger'; break
        if not has(x): out='closed'; break
    res[out]+=1
print(res)
