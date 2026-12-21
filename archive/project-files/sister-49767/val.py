"""Run concrete rebuilds of the sister step by step and classify every header visit (state D, 00 on the left,
header on the right) by the suffix of the left counter (cells between the last whole digit word and the 00)."""
import sys, random, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
M="1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"
T={}
for i,tr in enumerate(M.split('_')):
    for b in (0,1):
        s=tr[3*b:3*b+3]
        T[(i,b)]=None if s=='---' else (int(s[0]), 1 if s[1]=='R' else -1, 'ABCDEF'.index(s[2]))
rb=Rebuilder(M)
HD=("0110101","0110111")
def trace(H,n,N,maxsteps):
    left=rb.encode(N,"1"); tape=left+"00"+H+"11"*n+"1"
    t=collections.defaultdict(int,{i:int(ch) for i,ch in enumerate(tape)})
    pos=len(left)+2; st=3; vis=[]
    for s in range(maxsteps):
        if st==3 and t[pos-1]==0 and t[pos-2]==0 and "".join(str(t[pos+i]) for i in range(7)) in HD:
            r=(pos-2-1)%5
            suf="".join(str(t[i]) for i in range(pos-2-r,pos-2))
            # V word: pairs right of header up to the trailing 1
            hi=max(k for k,v in t.items() if v)
            vw="".join(str(t[i]) for i in range(pos+7,hi+1))
            vis.append((s,suf,"".join(str(t[pos+i]) for i in range(7)),vw, pos))
        tr=T[(st,t[pos])]
        if tr is None: return vis,'HALT',s
        t[pos]=tr[0]; pos+=tr[1]; st=tr[2]
    return vis,'max',maxsteps
if __name__=="__main__":
    H=sys.argv[1]; n=int(sys.argv[2]); N=int(sys.argv[3],0)
    r=rb.rebuild(H,n,N); print(r[:2], r[2] if r[0]=='OK' else '')
    vis,why,s=trace(H,n,N,r[1]+1)
    for v in vis: print(f"{v[0]:>8} {v[1]:>5}/{v[2][-3:]} V={v[3][:40]}{'...' if len(v[3])>40 else ''} len{len(v[3])}")
