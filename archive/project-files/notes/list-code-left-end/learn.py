import sys
# learn.py SAMPLES k T M out_prefix
fn,k,T,M,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
def cls(n): return n if n<T else T+(n-T)%M
def inc(c): return c+1 if c+1<T else (T if c+1==T else T+(c+1-T)%M)
class D:
    def __init__(s): s.ids={'B':0}; s.tr={}
    def sid(s,x):
        if x not in s.ids: s.ids[x]=len(s.ids)
        return s.ids[x]
    def add(s,a,b,x):
        s.tr[(s.sid(a),b)]=s.sid(x)
    def feed(s,cells):  # cells: list of (sym,len) runs from far end, first run nonblank
        st='B'; ctx=('B',)
        cur=None
        for sym,ln in cells:
            for i in range(ln):
                if cur is None:
                    nx=(ctx,sym,1)
                elif cur[1]==sym:
                    nx=(cur[0],sym,inc(cur[2]))
                else:
                    c2=(cur[0]+((cur[1],cur[2]),))[-k:]
                    nx=(c2,sym,1)
                prev=st if cur is None else cur
                s.add(prev,sym,nx); cur=nx
                if ln>3*M+T+3 and cur[2]>=T and i>T+2*M+2: # skip rest of long run quickly: cycle already recorded
                    rem=(ln-1-i)
                    # advance cur by rem increments
                    for _ in range(rem%M+M): 
                        n2=(cur[0],sym,inc(cur[2])); s.add(cur,sym,n2); cur=n2
                    break
    def write(s,fn):
        n=len(s.ids)
        with open(fn,'w') as f:
            f.write(f"{n} 0\n")
            for i in range(n):
                f.write(f"{s.tr.get((i,0),-1) if i else 0} {s.tr.get((i,1),-1)}\n")
L=D(); R=D()
for line in open(fn):
    if line.startswith('HALT'): continue
    a,b=line.split('|'); q,hh,w=map(int,a.split()); runs=list(map(int,b.split()))
    cells=[]; pos=0
    seq=[]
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
# ensure the blank state loops on 0 handled in write
L.write(out+'L.dfa'); R.write(out+'R.dfa')
print(len(L.ids),len(R.ids))
