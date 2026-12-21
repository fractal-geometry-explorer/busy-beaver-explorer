"""Exact accelerated TM simulator over run-length stacks with verified cycle acceleration.
Tape: L, cur, R. Stacks are lists, top = end; entries (word, count); word = tuple of cells nearest-first.
Acceleration: when the head crosses into a fresh copy of a run (w, n) and, at two such crossings of the same run,
the state and the B cells behind the head agree, and in between the head never went more than B cells behind the
earlier crossing, the segment repeats exactly; it is applied k times at once (keeping enough copies for lookahead)."""
import sys
def parse_tm(M):
    T={}
    for s,g in enumerate(M.split('_')):
        for y in range(2):
            t=g[3*y:3*y+3]
            T[(s,y)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
_dec={}
def decompose(w):
    if w in _dec: return _dec[w]
    out=[]; i=0; L=len(w)
    while i<L:
        best=(1,1)  # period, count
        for p in (1,2,3,4,6):
            if i+p>L: break
            c=1
            while i+(c+1)*p<=L and w[i+c*p:i+(c+1)*p]==w[i:i+p]: c+=1
            if c>=2 and c*p>best[0]*best[1]: best=(p,c)
        p,c=best
        if out and c==1 and p==1 and out[-1][1]==1 and len(out[-1][0])<64 and not (len(out)>=1 and False):
            out[-1]=(out[-1][0]+w[i:i+1],1)
        else: out.append((w[i:i+p],c))
        i+=p*c
    _dec[w]=out
    return out
def wlen(w): return len(w)
class Walker:
    def __init__(s,M,L,cur,R,q,B=48,K=8):
        s.T=parse_tm(M); s.S=[L,R]; s.len=[sum(len(w)*n for w,n in L), sum(len(w)*n for w,n in R)]
        s.cur=cur; s.q=q; s.steps=0; s.B=B; s.K=K; s.recs=[]; s.recid=None; s.halted=False; s.naccel=0; s.nstep=0
    def push(s,side,c):
        st=s.S[side]
        if st and st[-1][0]==(c,): st[-1]=((c,),st[-1][1]+1)
        else: st.append(((c,),1))
        s.len[side]+=1
    def pushrun(s,side,w,n):
        st=s.S[side]
        if st and st[-1][0]==w: st[-1]=(w,st[-1][1]+n)
        else: st.append((w,n))
        s.len[side]+=len(w)*n
    def pop(s,side):
        st=s.S[side]
        while True:
            if not st: return 0
            w,n=st[-1]
            if len(w)==1:
                if n>1: st[-1]=(w,n-1)
                else: st.pop()
                s.len[side]-=1; return w[0]
            if n>1: st[-1]=(w,n-1)
            else: st.pop()
            d=decompose(w)
            if len(d)==1 and d[0][1]==1:
                # raw word: split off first cell
                if len(w)>1: st.append((w[1:],1))
                s.len[side]-=1; return w[0]
            for sw,c in reversed(d):
                if st and st[-1][0]==sw: st[-1]=(sw,st[-1][1]+c)
                else: st.append((sw,c))
    def topcells(s,side,m):
        out=[]; st=s.S[side]; i=len(st)-1
        while len(out)<m and i>=0:
            w,n=st[i]; need=m-len(out)
            reps=min(n, need//len(w)+1)
            out.extend((w*reps)[:need]); i-=1
        out.extend([0]*(m-len(out)))
        return tuple(out)
    def removetop(s,side,m):
        cells=[s.pop(side) for _ in range(m)]
        return cells
    def run(s,maxsteps=None,maxiter=10**9,onrecord=None):
        T=s.T; it=0
        while it<maxiter:
            it+=1
            y=s.cur; tr=T[(s.q,y)]
            if tr is None: s.halted=True; return 'halt'
            wcell,d,nq=tr
            beh=0 if d==1 else 1; ahd=1-beh
            s.push(beh,wcell); s.q=nq; s.steps+=1; s.nstep+=1
            # records: update mins
            if s.recs:
                bl=s.len[s.recdir_beh]; al=s.len[1-s.recdir_beh]
                for r in s.recs:
                    if bl<r['minB']: r['minB']=bl
                    if al<r['minA']: r['minA']=al
            st=s.S[ahd]
            if onrecord is not None and not st:
                onrecord(s,d)
            if st and st[-1][1]>=3 and len(st)>0:
                w,n=st[-1]
                rid=(d,len(st),w)
                if rid!=s.recid: s.recs=[]; s.recid=rid; s.recdir_beh=beh
                win=s.topcells(beh,s.B)
                hit=None
                for r in s.recs:
                    if r['q']==s.q and r['win']==win and r['n']>n and r['minB']>=r['lb']-s.B:
                        hit=r; break
                if hit is not None:
                    p=hit['n']-n; delta=s.len[beh]-hit['lb']
                    la=max(0,s.len[ahd]-hit['minA'])
                    need=-(-la//len(w))+1
                    k=(n-need)//p
                    if k>=1 and delta>0:
                        X=s.topcells(beh,s.B+delta)[s.B:]
                        win_cells=s.removetop(beh,s.B)
                        s.pushrun(beh,tuple(X),k)
                        for c in reversed(win_cells): s.push(beh,c)
                        st=s.S[ahd]; w2,n2=st[-1]; assert w2==w and n2==n
                        st[-1]=(w,n-k*p); s.len[ahd]-=k*p*len(w)
                        s.steps+=k*(s.steps-hit['steps'])
                        s.naccel+=1; s.recs=[]; s.recid=None
                    # fallthrough
                if s.recid==rid:
                    s.recs.append({'q':s.q,'win':win,'n':n,'lb':s.len[beh],'minB':s.len[beh],'minA':s.len[ahd],'steps':s.steps})
                    if len(s.recs)>s.K: s.recs.pop(0)
            s.cur=s.pop(ahd)
            if maxsteps is not None and s.nstep>=maxsteps: return 'max'
        return 'iter'
