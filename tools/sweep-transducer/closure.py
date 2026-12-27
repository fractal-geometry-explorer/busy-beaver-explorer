"""Sweep-level closure check. usage: cl.py TM GRAMFILE K [H] [grow]
Invariant: at every turn-detection instant, every head-free K-window left of the head is in SL, right in SR,
and the window of radius R=H+K around the head is one of the explored event windows."""
import sys
tm=sys.argv[1]; K=int(sys.argv[3]); H=int(sys.argv[4]) if len(sys.argv)>4 else 8; GROW=len(sys.argv)>5
T={}
for i,b in enumerate(tm.split('_')):
    for r in range(2):
        t=b[3*r:3*r+3]; T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
S={'L':set(),'R':set()}
for l in open(sys.argv[2]):
    sd,h=l.split(); S[sd].add(format(int(h,16),'0%db'%K))
S['L'].add('0'*K); S['R'].add('0'*K)
R=H+K; M=H+1+R+K
sys.setrecursionlimit(10000)
added=0; fails=[]
def gram_ok(side,cells_tape_order):
    global added
    if cells_tape_order in S[side]: return True
    if GROW: S[side].add(cells_tape_order); added+=1; return True
    return False
def explore(ev0):
    """iterative exploration over event states; returns set of event states, or None on failure"""
    E={ev0}; todo=[ev0]; seen=set(); nsw=0
    while todo:
        d,q0,win=todo.pop()           # d=+1: sweeping right now. win: tape-order string of length 2R+1, head in the middle
        f=win if d>0 else win[::-1]   # forward order
        B='L' if d>0 else 'R'; F='R' if d>0 else 'L'
        def tape(s): return s if d>0 else s[::-1]
        # sweep state: (q, cur (forward order from base), x index in cur, ext index, oldtail)
        st0=(q0,f,R,R,f[-(K-1):])
        stack=[st0]
        while stack:
            st=stack.pop()
            key=(d,)+st
            if key in seen: continue
            seen.add(key); nsw+=1
            q,cur,x,ext,old=st
            # need the cell under the head
            if x>=len(cur):
                for c in '01':
                    if gram_ok(F,tape(old+c)): stack.append((q,cur+c,x,ext,(old+c)[1:]))
                continue
            tr=T[(q,int(cur[x]))]
            if tr is None:
                fails.append(('halt',d,q,tape(cur),x)); 
                if not GROW: return None,nsw
                continue
            w,mv,nq=tr
            cur=cur[:x]+str(w)+cur[x+1:]; x+= mv*d
            if x>ext: ext=x
            if x<ext-H:
                # event. make sure frontier >= ext+K-1 and >= x+R
                need=max(ext+K-1,x+R)
                front=[(cur,old)]
                while len(front[0][0])-1<need:
                    nf=[]
                    for c_,o_ in front:
                        for c in '01':
                            if gram_ok(F,tape(o_+c)): nf.append((c_+c,(o_+c)[1:]))
                    front=nf
                    if not front: break
                for c_,o_ in front:
                    ok=True
                    # head-free windows behind the head, fully known
                    for a in range(0,x-K+1):
                        if not gram_ok(B,tape(c_[a:a+K])): ok=False; fails.append(('behind',d,tape(c_[a:a+K])))
                    for a in range(x+1,len(c_)-K+1):
                        if not gram_ok(F,tape(c_[a:a+K])): ok=False; fails.append(('ahead',d,tape(c_[a:a+K])))
                    if not ok:
                        if not GROW: return None,nsw
                    # cells further behind than known: any chain of B-windows (those cells are unchanged)
                    backs=[c_]; xx=x
                    while xx-R<0:
                        backs=[c+b for b in backs for c in '01' if gram_ok(B,tape(c+b[:K-1]))]; xx+=1
                    for b in backs:
                        ev=(-d,nq,tape(b[xx-R:xx+R+1]))
                        if ev not in E: E.add(ev); todo.append(ev)
                continue
            # drop cells far behind
            ok=True
            while ext>M:
                if not gram_ok(B,tape(cur[:K])): ok=False; fails.append(('drop',d,tape(cur[:K]),tape(cur),x,'ev',win,q0)); break
                cur=cur[1:]; x-=1; ext-=1
            if not ok:
                if not GROW: return None,nsw
                continue
            stack.append((nq,cur,x,ext,old))
    return E,nsw
ev0=(1,0,'0'*(2*R+1))
rnd=0
while True:
    rnd+=1; added=0; fails=[]
    E,nsw=explore(ev0)
    print('round',rnd,'sweep states',nsw,'events',None if E is None else len(E),'added',added,'fails',len(fails), fails[:3],flush=True)
    if not GROW or added==0: break
    if rnd>30 or len(S['L'])+len(S['R'])>200000: print('giving up'); break
print('RESULT', 'CLOSED' if (E is not None and not fails) else 'NOT CLOSED', 'grams', len(S['L']),len(S['R']))
