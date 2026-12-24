#!/usr/bin/env python3
"""Every first step with three 1s strictly right of the head has the form: E or F reads 0 (writes 1, moves right), then D reads 0 in
front of 1 1 (writes 1, moves left), leaving B on a 1 with 1 1 1 to its right. This script branches over all unknown cells around
that configuration, up to MAXCELLS known cells, until the three 1s are gone or the machine halts. usage: birth_cases.py MAXCELLS"""
import sys
TM={('A',0):(1,1,'B'),('B',0):(1,1,'C'),('B',1):(0,-1,'D'),('C',0):(0,-1,'B'),('C',1):(0,1,'E'),('D',0):(1,-1,'B'),('D',1):(1,-1,'C'),('E',0):(1,1,'D'),('E',1):(1,1,'F'),('F',0):(1,1,'D'),('F',1):(1,1,'A')}
maxcells=int(sys.argv[1]); halts=[]; safe=[]; openb=[]
def explore(init):
    stack=[(dict(init),0,'B',dict(init),0)]
    while stack:
        t,p,s,orig,st=stack.pop()
        while True:
            if p not in t:
                if len(orig)>=maxcells: openb.append(orig); break
                for v in (0,1):
                    t2=dict(t); t2[p]=v; o2=dict(orig); o2[p]=v; stack.append((t2,p,s,o2,st))
                break
            rd=t[p]
            if (s,rd)==('A',1): halts.append((orig,st)); break
            w,m,s2=TM[(s,rd)]; t[p]=w; p+=m; s=s2; st+=1
            # three 1s strictly right of the head among known cells?
            ks=sorted(k for k in t if k>p); has=any(t.get(k)==1 and t.get(k+1)==1 and t.get(k+2)==1 for k in ks)
            if not has: safe.append((orig,st)); break
            if st>5000: openb.append(orig); break
def show(o):
    lo,hi=min(o),max(o); return ''.join('[' +str(o[i])+']' if i==0 else str(o.get(i,'?')) for i in range(lo,hi+1))
explore({0:1,1:1,2:1,3:1})
print('halting neighbourhoods (head B on the bracketed cell):',len(halts)); [print('  ',show(o),'after',st,'steps') for o,st in sorted(halts,key=lambda x:(len(x[0]),show(x[0])))[:40]]
print('safe neighbourhoods:',len(safe),' longest interval',max(st for _,st in safe)); print('undecided at',maxcells,'cells:',len(openb))
for o,st in sorted(safe,key=lambda x:-x[1])[:5]: print('   safe',show(o),st)
print('largest cell right of the head needed by a halting neighbourhood:',max(max(o) for o,_ in halts),'; by a safe one:',max(max(o) for o,_ in safe))
real={-8:1,-7:0,-6:0,-5:1,-4:0,-3:1,-2:0,-1:1,0:1,1:1,2:1,3:1}
import itertools
print('the neighbourhood seen in runs (blank, then 1 0 0 1 0 1 0 1 [1] 1 1 1):')
for k in range(-14,-8): real[k]=0
halts.clear(); safe.clear(); openb.clear(); explore(real); print('   halting',len(halts),'safe',[(show(o),st) for o,st in safe],'undecided',len(openb))
