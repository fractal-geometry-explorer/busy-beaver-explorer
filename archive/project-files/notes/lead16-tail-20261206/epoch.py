import sys, subprocess, collections, os
sys.path.insert(0,'/home/user/w')
from gen import *
import derive
TMn=sys.argv[1]; s=int(sys.argv[2]); W=int(sys.argv[3]) if len(sys.argv)>3 else 300000
out=subprocess.run(['/home/user/w/fr',TMn,str(s),str(s+W)],capture_output=True,text=True).stdout.split('\n')
recs=[l.split() for l in out if l]
cnt=collections.Counter(int(r[1]) for r in recs)
# candidate pairs P,P+2 with similar counts and left context patterns
pairs=[(p,cnt[p],cnt.get(p+2,0)) for p in cnt if cnt.get(p+2,0)>0 and abs(cnt[p]-cnt[p+2])<=2 and cnt[p]>20]
pairs.sort()
print('pairs',pairs)
P=max(p for p,_,_ in pairs)
vis=[r for r in recs if int(r[1])==P+2]
rights=[r[3] for r in vis]
# constant prefix
cp=0
while all(len(x)>cp for x in rights) and len(set(x[cp] for x in rights))==1: cp+=1
print('P',P,'visits',len(vis),'constprefix',cp, rights[0][:cp])
# alignment
best=None
for off in range(3):
  bad=sum(1 for r in rights for i in range(cp+off,len(r)-2,3) if r[i+1]=='1')
  print('off',off,'bad',bad)
  if bad==0 and best is None: best=off
step=int(vis[0][0])
subprocess.run(f'/home/user/w/dump {TMn} {step} > /tmp/ep.txt',shell=True)
tail=cp+best
ctx=Ctx('/tmp/ep.txt',tail,-2)
lead=open('/tmp/ep.txt').read().split()[2][ctx.h0+cp:ctx.h0+tail]
# lead: cells between const prefix and alignment (may vary) -- show
print('lead cells', set(r[cp:tail] for r in rights))
# verify sequence
seq=[r[3][tail:] for r in vis]
ok=0
for a,b in zip(seq,seq[1:]):
  o=ctx.g(a)[0].rstrip('0'); ok+= (o==b.rstrip('0'))
print('verified ticks',ok,'of',len(seq)-1)
print('sample', [sym(x,0)[1:] for x in seq[:5]])
if len(set(r[cp:tail] for r in rights))==1:
  ctx2=Ctx('/tmp/ep.txt',cp,-2)
  derive.derive(ctx2, rights[0][cp:tail], tail-cp, L=6, m=3)
