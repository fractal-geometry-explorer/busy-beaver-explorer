# compare roundsim with the TM: counter words at each absorb point (standard RecT with r starting 1^6)
exec(open('/home/user/work/model/roundsim.py').read())
import random, sys
rng=random.Random(int(sys.argv[1])); NT=int(sys.argv[2])
def tm_absorbs(ws,d0,toks,maxs):
    L=[1,0]+rlg(*d0)
    for d in reversed(ws): L+=rlg(*d)
    L+=[1,1,1,0,0]+[1]*12
    R=[]
    for t in toks:
        if t[0]=='Z': R+=[0]*t[1]
        elif t[0]=='M': R+=[1]*6
        else: R+=[1]*9+[0]+[1]*7
    R+=[0]*50; q='C'; out=[]
    for s in range(maxs):
        if q=='C' and L[:2]==[1,0] and not any(R):
            # parse to base
            i=2; ds=[]; okp=True
            while L[i:i+5]!=[1,1,1,0,0]:
                f=None
                for n in range(2,8):
                    for ff in range(2,8):
                        c=rlg(n,ff)
                        if L[i:i+len(c)]==c and L[i+len(c):i+len(c)+1]!=[] : f=((n,ff),c)
                if not f: okp=False; break
                ds.append(f[0]); i+=len(f[1])
            if okp and ds: return [(tuple(reversed(ds[1:])),ds[0])],'first'
        x=tm[(q,R[0])]
        if x is None: return out,'HALT'
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if not L: return out,'escL'
            R.insert(0,L.pop(0))
        q=n
    return out,'end'
ok=bad=fl=0
for t in range(NT):
    k=rng.randint(3,7); ws=[rng.choice([(3,2),(2,2),(3,3),(2,3)]) for _ in range(k)]; d0=rng.choice([(2,2),(3,3),(2,3)])
    toks=[]
    for p in range(rng.randint(1,2)):
        for j in range(rng.randint(1,3)): toks+=[('Z',rng.randint(7,25)),('M',)]
        toks+=[('Z',6),('T',)]
    toks+=[('Z',rng.randint(7,25)),('M',)]
    log=[]
    try: climb(ws,d0,toks,maxev=10**4,log=None if False else log)
    except (Flag,AssertionError) as e: fl+=1; print('flag',t,str(e)[:90]); continue
    m=[(x[1],x[2]) for x in log if x[0] in ('abs',)][-1:]
    tt,end=tm_absorbs(ws,d0,toks,400000)
    if m==tt: ok+=1
    else:
        bad+=1; print('DIFF',t,len(m),len(tt),end); 
        for a,b in zip(m,tt):
            if a!=b: print('  model',a,'\n  tm   ',b); break
print('ok',ok,'bad',bad,'flag',fl)
