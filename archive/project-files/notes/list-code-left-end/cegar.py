import sys, pickle, subprocess, os
# cegar.py MACHINE SAMPLES k T M K SEED  -> iterate
M_,fn,k,T,Mo,K,SEED=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]),sys.argv[7]
tag=f"c_{k}_{T}_{Mo}"
def inc(c): return c+1 if c+1<T else (T if c+1==T else T+(c+1-T)%Mo)
def nxt(cur,b):
    if cur=='B':
        return 'B' if b==0 else (('B',),1,1)
    ctx,sym,c=cur
    if sym==b: return (ctx,sym,inc(c))
    return ((ctx+((sym,c),))[-k:],b,1)
class D:
    def __init__(s): s.ids={'B':0}; s.inv=['B']; s.tr={(0,0):0}
    def sid(s,x):
        if x not in s.ids: s.ids[x]=len(s.ids); s.inv.append(x)
        return s.ids[x]
    def addb(s,i,b):
        s.tr[(i,b)]=s.sid(nxt(s.inv[i],b))
    def feed(s,runs):
        i=0
        for sym,ln in runs:
            for t in range(min(ln, T+2*Mo+2 if ln>T+2*Mo+2 else ln)):
                s.addb(i,sym); i=s.tr[(i,sym)]
            if ln>T+2*Mo+2:
                rem=ln-(T+2*Mo+2)
                for t in range(rem%Mo+Mo if rem>=Mo else rem):
                    s.addb(i,sym); i=s.tr[(i,sym)]
    def write(s,fn):
        n=len(s.inv)
        with open(fn,'w') as f:
            f.write(f"{n} 0\n")
            for i in range(n): f.write(f"{s.tr.get((i,0),-1)} {s.tr.get((i,1),-1)}\n")
pk=tag+'.pkl'
if os.path.exists(pk): L,R=pickle.load(open(pk,'rb'))
else:
    L=D(); R=D()
    for line in open(fn):
        if line.startswith('HALT'): continue
        a,b=line.split('|'); q,hh,w=map(int,a.split()); runs=list(map(int,b.split()))
        seq=[]; pos=0
        for r in runs:
            sym=1 if r>0 else 0; ln=abs(r); seq.append((sym,pos,ln)); pos+=ln
        left=[]; right=[]
        for sym,p0,ln in seq:
            if p0+ln<=hh: left.append((sym,ln))
            elif p0<hh: left.append((sym,hh-p0))
            if p0+ln>hh+1:
                st=max(p0,hh+1); right.append((sym,p0+ln-st))
        while left and left[0][0]==0: left.pop(0)
        right=right[::-1]
        while right and right[0][0]==0: right.pop(0)
        L.feed(left); R.feed(right)
    pickle.dump((L,R),open(pk,'wb'))
for it in range(200):
    L.write(tag+'L.dfa'); R.write(tag+'R.dfa')
    out=subprocess.run(['./dfa_ctl',M_,str(K),tag+'L.dfa',tag+'R.dfa',SEED,'100000000'],env=dict(os.environ,MISSMODE='1'),capture_output=True,text=True).stdout
    miss=[l.split()[1:] for l in out.splitlines() if l.startswith('MISS ')]
    last=[l for l in out.splitlines() if not l.startswith('  ') and not l.startswith('MISS ')]
    print(it,len(L.inv),len(R.inv),last[-2:],flush=True)
    if not miss: print(out[-3000:]); break
    for side,st,b in miss:
        (L if side=='0' else R).addb(int(st),int(b))
