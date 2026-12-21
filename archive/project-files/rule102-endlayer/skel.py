import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
def sk(t):
    out=[]; run=0
    for x in t:
        if regular(x): run+=1; continue
        if run: out.append('r'+str(run%2)); run=0
        m,s=x
        out.append(('e' if s==3 else (f'{m}${"" }' if s==END else f'{m}_{s}')) if not (s==3) else 'e')
    if run: out.append('r'+str(run%2))
    return ' '.join(out)
c=collections.Counter(sk(t) for t in seen)
print(len(c))
# defect count distribution
dc=collections.Counter(sum(1 for w in k.split() if not w.startswith('r')) for k in c.elements())
print(sorted(dc.items()))
for k,v in c.most_common(40): print(v,k)
md=collections.defaultdict(collections.Counter)
for t,d in seen.items():
    n=sum(1 for x in t if not regular(x))
    md[d][n]+=1
for d in sorted(md): print(d, sorted(md[d].items()))
