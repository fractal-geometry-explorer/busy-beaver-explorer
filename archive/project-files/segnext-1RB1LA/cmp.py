import sys, random
sys.path.insert(0,'/home/user/bbe/tools/sweep'); sys.path.insert(0,'/home/user/bbe/tools/deepmind/segmented/pair-1RB1LA')
sys.setrecursionlimit(100000)
import importlib.util
spec=importlib.util.spec_from_file_location('nc','/home/user/bbe/tools/deepmind/segmented/pair-1RB1LA/nextcheck.py')
src=open('/home/user/bbe/tools/deepmind/segmented/pair-1RB1LA/nextcheck.py').read().split('for var in')[0]
nc={}; exec(src,nc)
def splitT(z):
    for i,b in enumerate(z):
        if b: return (i, z[i+1:])
    return (len(z), [])
nc['splitT']=splitT
from maps import m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ as M
def enc(st):
    m,w,z=st; md={'m0':0,'m1':1,'m2':2}[m]
    return (md,len(w),sum(1<<i for i,b in enumerate(w) if b),len(z),sum(1<<i for i,b in enumerate(z) if b))
s=('m0',[False,False],[True]); t=M.START
for i in range(int(sys.argv[1])):
    assert enc(s)==t,(i,enc(s),t)
    if i<8: print(i,t[0],t[1],t[3])
    s2=nc['nxt'](s); t2,lab=M.step(t)
    if s2 is None: assert t2 is None; print('halt'); break
    s,t=s2,t2
print('orbit ok', i, 'wl',t[1],'zl',t[3])
# random valid states
random.seed(1); bad=0
for j in range(20000):
    m=random.choice(['m0','m1','m2']); zl=random.randint(1,12); z=[random.random()<.5 for _ in range(zl)]
    if True not in z: z[random.randrange(zl)]=True
    wl=random.randint(zl+1,zl+14); w=[random.random()<.5 for _ in range(wl)]
    st=(m,w,z)
    if not nc['valid'](st): continue
    a=nc['nxt'](st); b,_=M.step(enc(st))
    if (a is None) != (b is None) or (a is not None and enc(a)!=b): bad+=1; print('MISMATCH',st,a,b); break
print('random bad',bad)
