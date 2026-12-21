import sys
from parse import parse, fmt
rows=[l.split() for l in open(sys.argv[1])]
allr=[r for r in rows if len(r)==4]
idx=[i for i,r in enumerate(allr) if r[2]=='NEW']
def letters_at(W):
    L,rest=parse(W); d={}; x=0
    for j,ph in L: d[x]=(j,ph); x+=2*j+2
    return d,x,rest
for a in range(1,len(idx)):
    i=idx[a]; s0=allr[idx[a-1]]; e=allr[i-1]; n=allr[i]
    shift=len(n[3])-len(s0[3])  # placeholder
    pd,pend,prest=letters_at(e[3]); nd,nend,nrest=letters_at(n[3])
    # find shift maximizing exact boundary match
    best=max(range(0,len(n[3])), key=lambda s: sum(1 for q in pd if q+s in nd))
    out=[]
    for q in sorted(pd):
        if q+best in nd:
            o=pd[q]; nn=nd[q+best]
            out.append(('=' if o==nn else ('p' if o[0]==nn[0] else 'J'), o, nn))
        else: out.append(('X',pd[q],None))
    same=sum(1 for o in out if o[0]=='='); ph=sum(1 for o in out if o[0]=='p'); J=sum(1 for o in out if o[0] in 'JX')
    print(n[0],'L',e[1],'shift',best,'old letters',len(pd),'same',same,'phase-flip',ph,'size-change/lost',J, 'new prefix letters',sum(1 for q in nd if q<best))
