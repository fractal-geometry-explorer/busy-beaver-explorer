"""Are a few flags per stretch enough precision?  Replace every middle stretch of real tails by a random stretch with the
same flags, follow every parity sequence D round trips, and look for law instances outside the census."""
import sys, random, collections, pickle
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from collisions import Instances, census
from endlayer import MACHINES, fmt, regular, split
from endlaws import FastModel
MI=int(sys.argv[1]); D=int(sys.argv[2]); N=int(sys.argv[3]); FL=sys.argv[4]
M=FastModel(MACHINES[MI]); E=Instances(M)
U=pickle.load(open('/tmp/collisions_census_1000000_%s.pkl'%MACHINES[MI][:6],'rb'))[0]
seen=pickle.load(open('seen3_1M.pkl' if MI==3 else 'seen1000000.pkl','rb'))
def letters(sea): return [b for m,_ in sea for b in [1]+[0]*((m-1)//2)]
def flags(sea):
    z=letters(sea); f=[]
    if 'f' in FL: f.append(sea[0][0] if sea[0][0]<=3 else 'B%d'%(sea[0][0]%4))
    if 'l' in FL: f.append(sea[-1][0]==1)
    if 'p' in FL: f.append(len(sea)%2)
    if 'F' in FL: f.append(all(x[0]%4==3 for x in sea))
    if 'P' in FL: f.append(len(z)%2==0 and all(z[i]==z[i+1] for i in range(0,len(z),2)))
    if 'n' in FL: f.append(len(sea))
    return tuple(f)
def rnd_sea(fl):
    for _ in range(20000):
        n=random.randint(1,9); s=tuple((random.choice((1,1,3,5,7,9,11)),3) for _ in range(n))
        if flags(s)==fl: return s
    return None
def mutate(t):
    idx=[i for i,x in enumerate(t[:-1]) if not regular(x)]
    out=list(t[:idx[0]+1]); 
    for a,b in zip(idx,idx[1:]):
        sea=t[a+1:b]
        if sea and len(t)-b>4:
            s=rnd_sea(flags(sea))
            if s is None: return None
            out+=list(s)
        else: out+=list(sea)
        out.append(t[b])
    out+=list(t[idx[-1]+1:])
    return tuple(out)
random.seed(1)
cands=[t for t in seen if sum(1 for x in t[:-1] if not regular(x))>=2]
st=collections.Counter(); ex=collections.Counter(); exs={}
for k in range(N):
    t=mutate(random.choice(cands))
    if t is None: st['nosample']+=1; continue
    fr={t}; bad=None
    for d in range(D):
        nf=set()
        for u in fr:
            g,ins=E.ev(u)
            new=[x for x in ins if x not in U]
            if new: bad=(u,tuple(sorted(map(str,new)))); break
            if isinstance(g,str): bad=(u,('HALT',)); break
            for y in (0,1): nf.add(split(g,y))
        if bad: break
        fr=nf
    st['collision' if bad else 'clean']+=1
    if bad: ex[bad[1]]+=1; exs.setdefault(bad[1],(fmt(t),fmt(bad[0])))
print(FL, dict(st))
for k,v in ex.most_common(8): print(v,k,exs[k])
