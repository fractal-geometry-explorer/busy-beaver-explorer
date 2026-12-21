import sys
exec(open('cmp.py').read().split("s=('m0'")[0])
# random first, with true list iterInc
import random
random.seed(1); bad=0; cnt=0; labs={}
for j in range(30000):
    m=random.choice(['m0','m1','m2']); zl=random.randint(1,10); z=[random.random()<.5 for _ in range(zl)]
    if True not in z: z[random.randrange(zl)]=True
    wl=random.randint(zl+1,zl+5); w=[random.random()<.3 for _ in range(wl)]
    st=(m,w,z)
    if not nc['valid'](st): continue
    a=nc['nxt'](st); b,lab=M.step(enc(st)); cnt+=1; labs[lab]=labs.get(lab,0)+1
    if (a is None) != (b is None) or (a is not None and enc(a)!=b): bad+=1; print('MISMATCH',st,a,b); break
print('random states',cnt,'bad',bad,labs)
def fastinc(n,u):
    v=sum(1<<i for i,b in enumerate(u) if b)+n; l=max(len(u),v.bit_length())
    return [bool(v>>i&1) for i in range(l)]
nc['iterInc']=fastinc
s=('m0',[False,False],[True]); t=M.START
for i in range(int(sys.argv[1])):
    assert enc(s)==t,(i,)
    s2=nc['nxt'](s); t2,lab=M.step(t)
    if s2 is None: assert t2 is None; print('halt'); break
    s,t=s2,t2
print('orbit ok', i+1, 'wl',t[1],'zl',t[3])
