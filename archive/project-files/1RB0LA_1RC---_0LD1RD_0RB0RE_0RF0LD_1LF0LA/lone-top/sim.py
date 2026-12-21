import js, copy
T=js.T
def snapshot(): return (copy.deepcopy(js.L), copy.deepcopy(js.R), js.h, js.s)
def restore(sn):
    L,R,h,s=sn; js.L[:]=copy.deepcopy(L); js.R[:]=copy.deepcopy(R); js.h=h; js.s=s
def crit():
    # C reading 1, then exactly one 0, then 1
    R=js.R
    return js.s==2 and js.h==1 and len(R)>=2 and R[-1]==[0,1] 
def macro():
    """one macro; returns 'jump','step','halt'"""
    if js.s==2 and js.h==0 and js.try_jump(): return 'jump'
    s,h=js.s,js.h
    t=T[(s,h)]
    if t is None: return 'halt'
    w,d,nq=t
    L,R=js.L,js.R
    if nq==s:
        a,b=(R,L) if d==1 else (L,R)
        cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        elif not a and h==0: return 'runaway'
        js.push(b,w,cnt); js.h=js.pop1(a); return 'step'
    if d==1: js.push(L,w,1); js.h=js.pop1(R)
    else: js.push(R,w,1); js.h=js.pop1(L)
    js.s=nq
    return 'step'
