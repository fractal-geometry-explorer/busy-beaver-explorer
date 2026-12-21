import sys; sys.path.insert(0,'.')
import levelsim as LS
LV={13,51,241,1191,5941,29691,148441,742191}
prev=None; hist=[]
def log(r,s,g):
    global prev
    # frozen prefix up to the first marker-ish cell ('c' item other than leading '1 0')
    items=[]
    for x in g[2:]:
        if x[0]=='c': break
        items.append(x)
    # describe as level blocks and remainder groups
    desc=[];rem=[]
    for x in items:
        if x[0]=='U' and x[1] in LV:
            if rem: desc.append(tuple(rem)); rem=[]
            desc.append(('L',x[1]))
        elif x[0]=='t' and x[1] in LV: pass
        elif x[0]=='t': rem.append(x[1])
    key=tuple(d for d in desc if d[0]!='L')
    if key!=prev: hist.append((r,'%.3e'%s,[d for d in desc])); prev=key
LS.run(1e300,wall=float(sys.argv[1]),log=log)
for h in hist[-40:]: print(*h)
