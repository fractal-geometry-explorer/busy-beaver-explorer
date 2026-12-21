import sys,re,collections; sys.path.insert(0,'.')
from roundmap import *
ev=load(sys.argv[1]); R=rounds(ev); A=[levels(ev,r) for r in R]; T=[tape(ev,r) for r in R]; G=[gaps(t) for t in T]
def bottom(line):
    rs=[w for w in right_side(line) if w[0]=='D']
    R0=0
    for w in rs[::-1]:
        if w[1]==0: R0+=w[2]
        else: break
    c1=next((w[2] for w in rs[::-1] if w[1]==3 and w[2]>=2),0)
    return c1,R0
st=collections.defaultdict(collections.Counter)
for n,r in enumerate(R[:-1]):
    if len(A[n])<3: continue
    firsts={}
    for k in r['ret']:
        m=re.match(r'M[LJ]_PL P(\d+)',ev[k][1]); nn=int(m.group(1))
        if (nn+2)%3==0: firsts.setdefault((nn+2)//3,k)
    js=sorted(firsts)
    for a,b in zip(js,js[1:]):
        if b!=a+1 or a<2 or a not in A[n] or a+1 not in A[n]: continue
        c1a,Ra=bottom(ev[firsts[a]-1][2]); c1b,Rb=bottom(ev[firsts[b]-1][2])
        calls=(c1b-c1a)+((Rb-Ra)+2*(c1b-c1a))//2
        extra=calls-(A[n][a]['x']//2)*(2*a-1)
        key=(absg(G[n].get(a+1,[]),a+1)[0],A[n][a]['x']%2,A[n][a+1]['x']%2)
        st[key][(a,extra)]+=1
# test: extra = alpha + beta*j per key
good=bad=0;badk=[]
for k,v in st.items():
    pts=sorted({p for p in v})
    byj=collections.defaultdict(set)
    for j,e in pts: byj[j].add(e)
    if any(len(s)>1 for s in byj.values()): bad+=sum(v.values()); badk.append((k,dict(byj))); continue
    js=sorted(byj)
    if len(js)>=2:
        j0,j1=js[0],js[1]; e0,e1=byj[j0].pop(),byj[j1].pop()
        beta=(e1-e0)/(j1-j0); alpha=e0-beta*j0
        ok=all(abs(alpha+beta*j-list(byj[j])[0] if byj[j] else 0)<1e-9 for j in js[2:])
        byj[j0].add(e0); byj[j1].add(e1)
        if ok: good+=sum(v.values())
        else: bad+=sum(v.values()); badk.append((k,{j:sorted(s) for j,s in byj.items()}))
    else: good+=sum(v.values())
print('good',good,'bad',bad)
for k,d in badk[:8]: print(k, dict(sorted(d.items())))
