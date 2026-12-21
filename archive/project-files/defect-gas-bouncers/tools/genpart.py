# Generate Lean transit lemmas (particle rules) from synthetic collisions.
import sys,json
from tm import parse
from ptable import travel_sets, embed
def transit(M,w,dd,s0,x0,K=4,far=4,maxn=5000):
    T=parse(M);TR,TL=travel_sets(T)
    t=embed(w,400);p=x0;st=s0;L=len(w);n=0
    arr=None
    # run until arrival at adjacent cell
    while True:
        r=t[p];tr=T[(st,r)]
        if tr is None: return None
        wv,d,ns=tr;t[p]=wv;p+=d;st=ns;n+=1
        if (dd==1 and p==-1) or (dd==-1 and p==L): break
        if n>2000: return None
    a0=dict(t);p0=p;s_0=st;lo=hi=p;run=0;rdir=0;m=0;halted=False
    while m<maxn:
        r=t[p];tr=T[(st,r)]
        if tr is None: halted=True;break
        wv,d,ns=tr
        ts=((st,r) in (TR if d==1 else TL))
        if ts and d==rdir: run+=1
        elif ts: run=1;rdir=d
        else: run=0;rdir=0
        t[p]=wv;p+=d;st=ns;m+=1;lo=min(lo,p);hi=max(hi,p)
        if run>=K and ((rdir==1 and p>=L+far) or (rdir==-1 and p<=-1-far)): break
    return dict(p0=p0,s0=s_0,pre=a0,post=t,p1=p,s1=st,lo=lo,hi=hi,steps=m,halt=halted,exit=rdir)
def leanlist(cells):
    return '['+', '.join('true' if c else 'false' for c in cells)+']'
def lemma(M,ns,w,dd,s0,x0,name,doc):
    r=transit(M,w,dd,s0,x0)
    if r is None: return None,None
    lo,hi=r['lo'],r['hi']
    pre,post=r['pre'],r['post']
    p0,p1=r['p0'],r['p1']
    S='ABCDEF'
    lw=[pre[i] for i in range(p0-1,lo-1,-1)]; rw=[pre[i] for i in range(p0,hi+1)]
    if r['halt']:
        # halting: steps m reaches config with step none
        lw2=[post[i] for i in range(p1-1,lo-1,-1)]; rw2=[post[i] for i in range(p1,hi+1)]
        st=f'''/-- {doc} -/
theorem {name} (L R : Tape) :
    steps {r['steps']} ⟨app {leanlist(lw)} L, app {leanlist(rw)} R, .{S[r['s0']]}⟩ =
      some ⟨app {leanlist(lw2)} L, app {leanlist(rw2)} R, .{S[r['s1']]}⟩ ∧
    step ⟨app {leanlist(lw2)} L, app {leanlist(rw2)} R, .{S[r['s1']]}⟩ = none := ⟨rfl, rfl⟩
'''
        return st,r
    lw2=[post[i] for i in range(p1-1,lo-1,-1)]; rw2=[post[i] for i in range(p1,hi+1)]
    st=f'''/-- {doc} -/
theorem {name} (L R : Tape) :
    steps {r['steps']} ⟨app {leanlist(lw)} L, app {leanlist(rw)} R, .{S[r['s0']]}⟩ =
      some ⟨app {leanlist(lw2)} L, app {leanlist(rw2)} R, .{S[r['s1']]}⟩ := rfl
'''
    return st,r
if __name__=='__main__':
    M='1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA'
    T=parse(M);TR,TL=travel_sets(T)
    for j in range(4):
        x0=3+40+j
        r=embed('000',400)[x0]
        for s in range(6):
            if (s,r) in TL:
                st,res=lemma(M,'H144929','000',-1,s,x0,f't{j}{s}','test')
                if st: print(st); print(res['steps'],res['halt'],res['exit'])
