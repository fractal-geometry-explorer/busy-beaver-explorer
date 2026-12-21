import sys,collections,os;sys.path.insert(0,'/tmp/bc/ex')
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from absall import *
# gap rule with value labels decided per key
raw=collections.defaultdict(list)
for n in range(len(R)-1):
    for j in list(A[n]):
        if j in G[n] and j+1 in G[n+1] and j-1 in A[n]:
            g0,v0=ag(n,j); g1,v1=ag(n+1,j+1)
            raw[(g0,A[n][j]['x']%2,A[n][j-1]['x']%2)].append((g1,v0,v1))
bad=0; rules={}
for k,lst in raw.items():
    shapes={g for g,_,_ in lst}
    if len(shapes)>1: bad+=1; print('SHAPE',k,shapes); continue
    nv=len(lst[0][2]); lab=[]
    ok=True
    for i in range(nv):
        absv={v1[i] for _,_,v1 in lst}
        rels={tuple(v1[i]-x for x in v0) for _,v0,v1 in lst}
        if len(absv)==1: lab.append('=%d'%absv.pop())
        elif len(rels)==1: lab.append('X'+'%+d'%list(rels)[0][0] if rels and list(rels)[0] else '?')
        else: ok=False; lab.append('?')
    if not ok: bad+=1; print('VALUE',k,[(g,v0,v1) for g,v0,v1 in lst][:6])
    rules[k]=(lst[0][0],lab,len(lst))
print('gap rules',len(rules),'bad',bad,'cases',sum(len(l) for l in raw.values()))
for nm in ('eaten','loss'):
    t,nd=T3[nm]; print(nm,'keys',len(t),'nondet',len(nd),'cases',sum(sum(v.values()) for v in t.values()))
import json
json.dump({'gap':{repr(k):v for k,v in rules.items()},'eaten':{repr(k):dict(v) for k,v in T3['eaten'][0].items()},'loss':{repr(k):dict(v) for k,v in T3['loss'][0].items()}},open('/tmp/bc/ex/rules_tab.json','w'),indent=0)
