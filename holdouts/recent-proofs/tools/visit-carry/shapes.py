"""Distinct overflow shapes: at each overflow, the side that overflowed and the other side's first letters, with
run lengths >= 2 replaced by '+'. A finite, recurring set of shapes would be the start of a closed abstract model."""
import sys, time, math, re, json
from collections import Counter
from lazy6 import Batched6
from canon import canon, cellsof
sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
cfg=[l.split() for l in open(sys.argv[1]) if l.strip()]; secs=float(sys.argv[2]); out=open(sys.argv[3],'w')
for tm,a,b in cfg:
    z=Batched6(tm,sp(a),sp(b)); last=(0,0); t0=time.time(); shapes=Counter(); first={}; n=0; skipped=0
    while time.time()-t0<secs:
        if z.run_batched(50): print('HALT',tm); break
        o=(z.Ls.overflows,z.Rs.overflows)
        if o==last: continue
        trig='L' if o[0]!=last[0] else 'R'; last=o; n+=1
        try:
            cl=cellsof(z.Ls); cr=cellsof(z.Rs)
        except Exception: skipped+=1; continue
        L=canon(z.Ls,cl[:60]).split()[:5]; R=canon(z.Rs,cr[:60]).split()[:5]
        f=lambda ws: ' '.join(re.sub(r'\*\d+','+',w) for w in ws)
        sh=(trig,'ABCDEF'[z.q],z.h,f(L),f(R))
        shapes[sh]+=1
        if sh not in first: first[sh]=n
    lg=round(math.log10(max(1,z.rawsteps())),1)
    newlate=sum(1 for s,i in first.items() if i>n/2)
    rec=dict(tm=tm,log10=lg,overflows=n,shapes=len(shapes),new_in_second_half=newlate,skipped=skipped,
             top=[[' / '.join(map(str,s)),c] for s,c in shapes.most_common(8)])
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(tm,'log10',lg,'overflows',n,'shapes',len(shapes),'new in 2nd half',newlate,flush=True)
