import sys, js, sim
stop=int(sys.argv[1]); lo,hi=int(sys.argv[2]),int(sys.argv[3])
m=0
while m<stop:
    m+=1; sim.macro()
# now at a snapshot
print('snapshot R top:', js.R[-6:], 'h',js.h,'s',js.s)
sn=sim.snapshot()
nR=len(js.R)
res={}
for g in range(lo,hi):
    sim.restore(sn)
    assert js.R[-1][0]==0
    js.R[-1][1]=g
    out=None; k=0
    while k<5_000_000:
        k+=1
        if sim.crit(): out='CRIT'; break
        r=sim.macro()
        if r!='step' and r!='jump': out=r; break
        if r=='jump':
            p=js.parse_rect()
            if len(js.R)<=nR-2: out='passed'; break
            if len(p[0])+1<=2: out='descended'; break
    res.setdefault(out,[]).append(g)
for k,v in res.items(): print(k,len(v),v[:20])
