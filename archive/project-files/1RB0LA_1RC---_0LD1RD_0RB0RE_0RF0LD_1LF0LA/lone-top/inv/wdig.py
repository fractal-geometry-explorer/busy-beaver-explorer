exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
def rlw(n,f): return [1]*n+[0]+[1]*f+[0]
def run_until(L,q,R,cond,maxs=5000):
    L=list(L); R=list(R)
    for s in range(maxs):
        c=cond(L,q,R)
        if c: return c
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if not L: return ('escL',q,''.join(map(str,R[:30])))
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
DEEP=Rl['2']+Rl['0']
for (n,f) in [(2,2),(3,2),(4,3),(4,4),(4,2),(2,4)]:
    W=rlw(n,f)
    res=run_until(W+DEEP,'A',[0,0,0,0]+[1,0,1,1,0,1]+[0]*30, lambda L,q,R: ('ok',''.join(map(str,R[:20]))) if len(L)==len(DEEP) and q=='A' else None)
    print((n,f),res)
print({d:''.join(map(str,Er[d])) for d in Er})
def btw(n,f): return [1,1]+[0]*(f-2)+[1,1,1]+[0]*(n-2)
for d in 'm0123': assert btw(*{'m':(3,2),'0':(2,2),'1':(3,3),'2':(2,3),'3':(3,4)}[d])==bt[d],d
for (n,f) in [(4,3),(4,4)]:
  for prev in 'm012':
    L=dec[prev]+dec['2']+[1,1,0,0]+[1]*5
    R=btw(n,f)+[1]+bt['2']+[1]+[1,1]+[0,1,1,1,0,0,0]+[0]*30
    k=len(btw(n,f))+1
    # stop when head reaches start of bt['2'] in state C
    res=run_until(L,'C',R,lambda L,q,RR: ('C-at-next', ''.join(map(str,L[:12]))) if q=='C' and len(RR)==len(R)-k and RR[:len(bt['2'])+1]==bt['2']+[1] else None)
    print((n,f),'prev',prev,res)
