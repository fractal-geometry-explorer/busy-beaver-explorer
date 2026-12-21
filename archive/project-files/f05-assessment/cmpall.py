import sys,json; sys.path.insert(0,'.')
import frames, gen_twins, gen_starttwins
R={}
for line in open('/tmp/claude-0/sig30.jsonl'):
    d=json.loads(line); R[d['m']]=d
fam={m:(fr,fa,st) for m,fr,fa,st in frames.FAMILY}
known=set(map(frozenset,gen_twins.PAIRS+gen_starttwins.PAIRS))
ms=sorted(R)
def agree(a,b):
    # number of trailing-aligned events where lists agree except first block
    ta,tb=R[a]['top'],R[b]['top']
    best=0
    for off in range(-3,4):
        cnt=0;last=0
        for i in range(len(ta)):
            j=i+off
            if 0<=j<len(tb) and ta[i][1:]==tb[j][1:] and len(ta[i])>1: cnt+=1; last=i
        best=max(best,cnt)
    return best
for i,a in enumerate(ms):
    for b in ms[i+1:]:
        n=agree(a,b)
        if n>=5: print(n, len(R[a]['top']),len(R[b]['top']), 'KNOWN' if frozenset((a,b)) in known else 'new', a,fam[a][2],b,fam[b][2])
print(len(R),"machines; missing:",[m for m in fam if m not in R])
