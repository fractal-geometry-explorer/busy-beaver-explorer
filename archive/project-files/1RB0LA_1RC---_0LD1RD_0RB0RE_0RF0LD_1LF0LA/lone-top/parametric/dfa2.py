exec(open('/tmp/gc/rpn.py').read())
A=['m','0','1','2','3','P0','P2','PM','F4']
T={'S':{'m':'Q0','0':'Z0','1':'Q0','2':'Q1'},
'Z0':{'m':'Q2','0':'Q2','1':'Q2','2':'Z0','3':'Z3','P0':'Q4','PM':'Q4','F4':'Q5'},
'Z3':{'m':'Q0','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','F4':'Q5'},
'Q0':{'m':'Q0','0':'Q2','1':'Q2','2':'Q2','3':'Q3','P0':'Q4','P2':'Q4','F4':'Q5'},
'Q1':{'m':'Q2','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','PM':'Q4'},
'Q2':{'m':'Q2','0':'Q2','1':'Q2','2':'Q2','3':'Q3','P0':'Q4','P2':'Q4','PM':'Q4','F4':'Q5'},
'Q3':{'m':'Q2','0':'Q2','1':'Q2','2':'Q1','P0':'Q4','PM':'Q4','F4':'Q5'},
'Q4':{'m':'Q4','0':'Q4','1':'Q4','2':'Q4','3':'Q5'},
'Q5':{'m':'Q4','0':'Q4','1':'Q4','2':'Q5'}}
Q=list(T)
def run(q,w):
    for a in w:
        q=T[q].get(a)
        if q is None: return None
    return q
# language inclusion L(q1) ⊆ L(q2): greatest fixpoint
inc={(a,b) for a in Q for b in Q}
ch=True
while ch:
    ch=False
    for (a,b) in list(inc):
        for x,na in T[a].items():
            nb=T[b].get(x)
            if nb is None or (na,nb) not in inc: inc.discard((a,b)); ch=True; break
def le(a,b): return (a,b) in inc
STD3={'m','0','1','2'}
probs=[]
for q in Q:
    for p in A:
        for c in A:
            r=run(q,[p,c])
            if r is None: continue
            if c not in STD3 and (p,c) not in THRU and (p,c) not in RST: probs.append(('stuck',q,p,c))
            if (p,c) in THRU or (p,c) in RST:
                a,b=THRU.get((p,c)) or RST.get((p,c))
                r2=run(q,[a,b])
                if r2 is None or not le(r,r2): probs.append(('step',q,p,c,a,b,r,r2))
                if (p,c) in RST and run(q,[a]) is None: probs.append(('prefix',q,p,c,a))
print(probs)
print(sorted(inc))
