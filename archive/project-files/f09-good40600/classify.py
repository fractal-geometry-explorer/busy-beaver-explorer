"""Classify accel's concrete trips (beyond plain simulation) by the theorems of top.check."""
import sys, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/bb6-1RB1RF_1LC0LB/py')
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
import accel, counter, top, family, rework
fams=[family.Family(t) for t in family.load()]
proved=set(top.load_shapes())
def norm(t):
    return counter.blocks([('P',x) if isinstance(x,int) else int(x) for x in t])
N=int(float(sys.argv[1]))
tally=collections.Counter(); prev=None
unl=collections.Counter()
for s,trips,t,kind in accel.run(N):
    nj=len(accel.JUMPS)
    if kind!='bulk' and prev is not None:
        a,b=norm(prev),t
        if nj!=prevj:
            tally['jumped']+=1
        elif kind=='proved':
            tally['counter']+=1
        else:
            fp=family.predict(fams,a)
            if fp is not None:
                tally['family' if fp[1]==counter.tape_str(b) else 'WRONG']+=1
            else:
                wp=rework.predict(a)
                if wp is not None:
                    tally['wall' if counter.tape_str(wp)==counter.tape_str(b) else 'WRONG']+=1
                else:
                    c=top.cut(a)
                    if 'long' in c: tally['long']+=1
                    else:
                        ok=counter.tape_str(top.predict(c))==counter.tape_str(b)
                        k=('proved' if c['start'] in proved else 'unlisted') if ok else 'WRONG'
                        tally[k]+=1
                        if k in ('unlisted','WRONG'):
                            unl[(k,c['start'])]+=1; print('NEW',k,f'{float(s):.3e}',c['start'],flush=True)
    prev=t; prevj=nj
    if kind!='bulk' and sum(tally.values())%200==0:
        print(f'{float(s):.3e}',dict(tally),flush=True)
print('END',f'{float(s):.3e}',dict(tally))
for k,v in unl.most_common(): print(v,k)
