import sys,re,time; sys.path.insert(0,'/tmp/wc'); from m2rle import *
lines=open(sys.argv[1]).read().split('\n')
res=eval([l for l in lines if l.startswith('residues')][0].split(' ',1)[1])
# bonuses: recompute from the chain via phase.c-like logic is not stored; take them from stand-in runs
import subprocess
from itertools import groupby
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def zmap(z):
    k,r=divmod(z,4); return 6*k+1 if r==1 else 6*k+7
P='1'*14; cs=[]
for r in res[:-1]:
    base=4*len(P)+40; zs=base+r-(base%4)
    p.stdin.write(f"{P} {zs}\n"); p.stdin.flush(); o=p.stdout.readline().split()
    cs.append(int(o[1])-zmap(zs)); P=o[0]
def seq(z):
    out=[]
    for i in range(len(res)):
        out.append(z%4)
        if i<len(cs): z=zmap(z)+cs[i]
    return out
n=len(res); M=2**(n+3)
# lift
cands=[r for r in range(4) if r==res[0]]
for m in range(3,n+4):
    mod=2**m; new=[]
    for a in cands:
        for x in (a,a+mod//2):
            s=seq(x+ (1<<200))  # large offset keeps class
            if s[:m-1]==res[:m-1]: new.append(x)
    cands=sorted(set(new))
big=1<<200
z0s=[a for a in cands if seq(a+big)==res]
print('classes mod 2^%d:'%(n+3),z0s[:3], 'cs',cs)
z0=z0s[0]
while z0< 4*14+40: z0+=2**(n+3)
print('smallest z0',z0, 'seq ok', seq(z0)==res)
# exact run
t=time.time()
L=from_str('1'*14,z0); R=[]; q='B'; head=0; total=0
for i in range(len(res)+1):
    r=run(L,R,q,head,maxmacro=3); total+=r[5]
    if r[0]=='HALT': print('HALT during phase',i,'macro start'); break
    r=run(r[1],r[3],r[4],r[2],stop=phase_stop,maxmacro=10**7); total+=r[5]
    if r[0]!='stop':
        print(r[0],'in phase',i,'after',total,'steps; state',r[4],'head',r[2],'L tail',r[1][-8:], 'R',r[3][-4:]); break
    L,head,R,q=r[1],r[2],r[3],r[4]
    zz=L[-1][1]; print(i,'z mod 4',zz%4, 'expected',res[i+1] if i+1<len(res) else None,'bits',zz.bit_length())
print('time',time.time()-t)
