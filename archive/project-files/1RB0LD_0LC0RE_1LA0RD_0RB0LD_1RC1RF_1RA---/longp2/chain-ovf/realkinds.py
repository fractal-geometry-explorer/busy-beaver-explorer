import sys,os,re,collections
exec(open('/tmp/w/rr/runpre.py').read().split("for li in range")[0])
exec(open('/tmp/w/rr/runkinds2.py').read().split("if __name__")[0].split("M={")[0].replace("exec(open('/tmp/w/fam/kinds2.py').read().split(\"def run(words)\")[0])",""))
RW=ca.RW if hasattr(ca,'RW') else None
def dp(cells):
    n=len(cells); ok=[set() for _ in range(n+1)]; ok[0]={0,1,2,3}
    for j in range(1,n+1):
        for r,e,ty,nx in RW:
            L=len(e)
            if L<=j and nx in ok[j-L] and cells[j-L:j]==e: ok[j].add(ty)
    return ok
res=collections.Counter(); bad=[]
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    t0=find_start(li)
    if t0 is None: res['nostart']+=1; continue
    tape,p,s,lo,hi=load(li)
    for _ in range(t0): p,s=step(tape,p,s)
    B0=p; b=p-2
    pre=''.join(str(tape.get(i,0)) for i in range(lo,b+1))
    # boundaries of the tok reading
    ends=[]; i=lo+2
    ends.append(lo+1)
    while i<=b:
        for w in ('1000','1010','110'):
            if pre.startswith(w,i-lo): i+=len(w); ends.append(i-1); break
        else: break
    if i<=b: res['pre not tokenised']+=1; continue
    t=0; ov=False; trans=[]; pend=None
    while t<3000000:
        np_,ns=step(tape,p,s); t+=1
        if p==b+1 and np_==b: pend=ns
        elif p==b and np_==b+1: trans.append((pend,ns))
        if np_<lo: ov=True
        p,s=np_,ns
        if ov and p==B0: break
    else: res['no return']+=1; continue
    L=min(tape); post=''.join(str(tape.get(j,0)) for j in range(L,b+1))
    z=len(post)-len(post.lstrip('0')); cells=post[z:]; okk=dp(cells)
    out=[]
    for e in ends:
        idx=e-L+1-z
        for u in range(0,6):
            if idx-u>=0 and okk[idx-u]: out.append((u,tuple(sorted(okk[idx-u])))); break
        else: out.append(None)
    clean=all(k is not None and k[0]==0 for k in out)
    res[('clean' if clean else 'unclean')]+=1
    res[('front',out[-1],tuple(trans[:4]))]+=1
    if not clean: bad.append((li,[ (j,k) for j,k in enumerate(out) if k is None or k[0]]))
for k,v in sorted(res.items(),key=str): print(v,k)
for x in bad[:20]: print(x)
