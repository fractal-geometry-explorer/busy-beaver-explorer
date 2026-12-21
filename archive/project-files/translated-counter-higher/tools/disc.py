# Discover bottom transitions in busycoq form for the holdout.
import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from half2 import T
DEC={'m':[1,1,0,1,1,0,1],'0':[1,0,1,1,0,1],'1':[1,1,0,1,1,1,0,1],'2':[1,0,1,1,1,0,1],'3':[1,1,0,1,1,1,1,0,1]}
RL={'m':[1,1,1,0,1,1,0],'0':[1,1,0,1,1,0],'1':[1,1,1,0,1,1,1,0],'2':[1,1,0,1,1,1,0],'3':[1,1,1,0,1,1,1,1,0]}
TBL={'1':[1,1,0,1,1,1,0,0],'2':[1,0,1,1,1,0,0],'3':[1,1,0,1,1,1,1,0,0],'L':[1,1,0,0]}
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(4,3)}
INV={v:k for k,v in SPT.items()}
WALL=40
def sp(l): return list(reversed(l))
def parse_stack(tape,lo,h):
    # left of h: wall ones from lo, then [0] spacer, then tokens 0 1^n ... up to h-1
    i=lo
    while tape.get(i,0)==1: i+=1
    if i>=h: return None
    i+=1; toks=[]
    while i<h:
        if tape.get(i,0)!=0: return None
        i+=1;n=0
        while i<h and tape.get(i,0)==1: n+=1;i+=1
        if n==0: return None
        toks.append(n)
    if not toks: return None
    if len(toks)%2: 
        if toks[0]!=3: return None
        top='L'; rest=toks[1:]
    else:
        top=INV.get((toks[0],toks[1])); rest=toks[2:]
        if top is None: return None
    ds=[INV.get((rest[j],rest[j+1])) for j in range(0,len(rest),2)]
    if None in ds: return None
    return top,''.join(ds)
def copyend_tape(t,V,r):
    left=[1]*3+[0]+[1]*WALL+sp(TBL[t])
    for d in V: left+=sp(DEC[d])
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate([1,1]+r): tape[i]=c
    return tape,-len(left)+4
def nxt(tape,lo,h,q,steps=200000,skip=0):
    minh=h
    for st in range(steps):
        if st>=1:
            if q==0 and all(tape.get(h+k,0)==0 for k in range(4)):
                p=parse_stack(tape,lo,h)
                if p: return 'erase',st,p,h,minh,tape
            if q==2 and tape.get(h-1)==1 and tape.get(h-2)==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0:
                p=parse_stack(tape,lo,h-2)
                if p: return 'RecT',st,p,h,minh,tape
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq;minh=min(minh,h)
    return None
def rightstr(tape,h,n=40): return ''.join(str(tape.get(i,0)) for i in range(h,h+n))
if __name__=='__main__':
    t,V,r=sys.argv[1],sys.argv[2],eval(sys.argv[3])+[0]*60
    tape,lo=copyend_tape(t,V,r)
    res=nxt(tape,lo,0,2)
    k,st,p,h,minh,tape=res
    print(k,st,p,'h',h,'minh',minh,'right',rightstr(tape,h))
def chain(t,V,r,maxn=30,verbose=True):
    out=[]
    for it in range(maxn):
        tape,lo=copyend_tape(t,V,r+[0]*80)
        res=nxt(tape,lo,0,2)
        if res is None: out.append(('NONE',)); break
        k,st,p,h,minh,tape=res
        if k=='RecT':
            out.append(('RecT',p,rightstr(tape,h,30).rstrip('0'))); break
        # erase-start: right after 4 zeros
        rr=rightstr(tape,h+4,len(r)+20)
        rr=[int(c) for c in rr.rstrip('0')]
        out.append(('cp',t,V,''.join(map(str,r)),'->',p[0],p[1],''.join(map(str,rr)),'minh',minh))
        t,V,r=p[0],p[1],rr
    if verbose:
        for o in out: print(*o)
    return out
