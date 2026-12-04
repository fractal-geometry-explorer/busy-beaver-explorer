import json,known,sys
import os
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','holdouts')
def status(m):
    p=os.path.join(R,m,'status.json')
    if os.path.exists(p): return json.load(open(p)).get('decision') or 'open'
    return 'not-holdout'
v=json.load(open(sys.argv[3] if len(sys.argv)>3 else 'verified.json'))
th=float(sys.argv[1]) if len(sys.argv)>1 else 0.95
minlen=int(sys.argv[2]) if len(sys.argv)>2 else 30
edges=[]
for n,a,b,s in v:
    best=max(s.items(),key=lambda kv: min(x[0] if x else 0 for x in kv[1]))
    q=min(x[0] if x else 0 for x in best[1]); L=min(x[2] if x else 0 for x in best[1])
    if q<th or L<minlen: continue
    sa,sb=status(a),status(b)
    if sa=='not-holdout' and sb=='not-holdout': continue
    k='KNOWN' if known.comp(a,b) else 'NEW'
    edges.append((k,a,b,best[0],q,L,[x[3] for x in best[1]],sa,sb,n))
print(sum(e[0]=='KNOWN' for e in edges),'known edges recovered;',sum(e[0]=='NEW' for e in edges),'new')
# components of new edges, after merging known
par={}
def f(x):
    par.setdefault(x,x)
    while par[x]!=x: x=par[x]
    return x
for e in edges: par[f(known.f(e[1]))]=f(known.f(e[2]))
comps={}
for e in edges:
    if e[0]=='NEW': comps.setdefault(f(known.f(e[1])),[]).append(e)
for r,es in comps.items():
    ms=sorted(set([e[1] for e in es]+[e[2] for e in es]))
    print('== component: ', len(ms),'machines')
    for m in ms: print('   ',m,status(m))
    for e in es: print('  ',e[3],e[4],'len',e[5],'shift',e[6],e[1][:20],e[2][:20])
