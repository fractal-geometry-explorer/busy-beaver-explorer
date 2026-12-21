import sys, subprocess, random
import m2exec as m
N=float(sys.argv[1]); K=int(sys.argv[2])
# record all event states of the fast run
evs=[]
s=m.blank_start()
while s.steps<N:
    evs.append((s.steps,s.pos,s.x,list(s.bits),list(s.ys)))
    if not m.drain(s): m.exceptional(s)
random.seed(1)
pick=sorted(set(random.sample(range(len(evs)),min(K,len(evs)))) | set(range(min(30,len(evs)))) | {len(evs)-1})
inp="\n".join(str(evs[i][0]) for i in pick)+"\n"
out=subprocess.run(['./chk',m.M,'1'],input=inp,capture_output=True,text=True).stdout.strip().split('\n')
ok=0
for i,line in zip(pick,out):
    t,p,x,b,y=evs[i]
    f=line.split()
    exp="".join(map(str,m.enc(x,b,y) if hasattr(m,'enc') else []))
    c=[0]+[1,0]*x
    for bb,yy in zip(b,y): c+=[bb]+[1,0]*yy
    while c and c[-1]==0: c.pop()
    exp="".join(map(str,c))
    good=(f[1]=='A' and int(f[2])==p and f[3]=='1' and (f[4] if len(f)>4 else '')==exp)
    ok+=good
    if not good: print('MISMATCH',t,p,x,b[:8],y[:8],line[:120])
print(len(evs),'events in the fast run;',ok,'of',len(pick),'checked against direct simulation; last step',evs[-1][0])
