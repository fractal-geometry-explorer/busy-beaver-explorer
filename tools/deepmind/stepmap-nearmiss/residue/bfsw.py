import sys,collections


from cps import Map, match, build
H='#'
def bfs(path,nR,C,m,cap,K):
    # reuse pds internals by re-implementing small pieces
    M=Map(path)
    src=open('pds.py').read()
    RSYM=['L2','L5']; CNTS=list(range(1,C))+[('G',r) for r in range(m)]
    ALLRUNS=[(s,c) for s in RSYM for c in CNTS]
    def norm(c): return ('G',c%m) if isinstance(c,int) and c>=C else c
    def inc(c): return norm(c+1) if isinstance(c,int) else ('G',(c[1]+1)%m)
    def dec(c):
        if isinstance(c,int): return [c-1]
        out=[('G',(c[1]-1)%m)]
        if C%m==c[1]%m: out.append(C-1)
        return out
    UNK='?'
    def rpop(w):
        top=w[0]
        if top==H: return [(H,w)]
        if top==UNK:
            out=[(H,(H,))]
            for r in ALLRUNS: out+= rpop((r,UNK))
            return out
        s,c=top; out=[]
        for c2 in dec(c):
            if c2==0: out.append((s,w[1:]))
            else: out.append((s,((s,c2),)+w[1:]))
        return out
    def rpush(w,e):
        if w[0] not in (H,UNK) and w[0][0]==e: w2=((e,inc(w[0][1])),)+w[1:]
        else: w2=((e,1),)+w
        runs=[x for x in w2 if x not in (H,UNK)]
        if len(runs)>nR: return tuple(runs[:nR])+(UNK,)
        return w2
    def runpack(w,d):
        res=[((),w)]
        for _ in range(d):
            nr=[]
            for el,ww in res:
                if el and el[-1]==H: nr.append((el+(H,),ww)); continue
                for e,w2 in rpop(ww): nr.append((el+(e,),w2))
            res=nr
        return res
    s0=('mD',(H,),())
    par={s0:None}; q=collections.deque([s0])
    while q:
        st=q.popleft(); mode,Rw,L=st
        eL=tuple(L[:4])+(H,)*(4-min(4,len(L)))
        for eR,wR in runpack(Rw,2):
            for patL,patR,res in M.rules[mode]:
                env={}
                if match(patL,eL,env,'L') and match(patR,eR,env,'R'): break
            if res is None:
                p=[];x=st
                while x: p.append(x); x=par[x]
                for y in p[::-1]: print(y[0],'L=',list(y[2]),'R=',y[1])
                return
            m2,xL,xR=res
            oL,pL=build(xL,env,'L'); oR,pR=build(xR,env,'R')
            R2=(H,) if pR is None else wR
            if pR is not None:
                for e in reversed([x for x in eR[pR:] if x!=H]): R2=rpush(R2,e)
            for e in reversed(oR): R2=rpush(R2,e)
            L2=tuple(oL)+(() if pL is None else L[pL:])
            if len(L2)>K or any(v>cap for v in L2): continue
            s2=(m2,R2,L2)
            if s2 not in par: par[s2]=st; q.append(s2)
    print('no halt within K')
a=sys.argv
bfs(a[1],int(a[2]),int(a[3]),int(a[4]),int(a[5]),int(a[6]))
