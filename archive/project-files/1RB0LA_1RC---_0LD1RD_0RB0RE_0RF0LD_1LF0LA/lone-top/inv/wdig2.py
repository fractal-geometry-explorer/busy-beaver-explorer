exec(open('wdig.py').read().split("for (n,f) in [(2,2)")[0])
def btw(n,f): return [1,1]+[0]*(f-2)+[1,1,1]+[0]*(n-2)
def sim(L,q,R,stop,maxs=5000):
    L=list(L); R=list(R)+[0]*50
    for s in range(maxs):
        c=stop(L,q,R)
        if c: return c
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else:
            if not L: return ('escL',q)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
ErS={d:Er[d] for d in Er}
for (n,f) in [(4,3),(4,4)]:
  for prev in 'm012':
   for nxt in ['2','0','m']:
    DEEP=dec['2']+[1,1,0,0]+[1]*5
    L0=dec[prev]+DEEP
    R0=btw(n,f)+[1]+bt[nxt]+[1]+[1,1]+[0,1,1,1,0,0,0]
    k=len(btw(n,f))+1
    def stop(L,q,R):
        if q=='C' and len(L)==len(L0)+k: return ('decoded', ''.join(map(str,L[:len(L)-len(DEEP)])))
        if q=='A' and len(L)==len(DEEP)+1 and R[0]==0:
            for x in Er:
                if R[1:1+len(Er[x])]==Er[x]:
                    return ('left','Er',x,'rest',''.join(map(str,R[1+len(Er[x]):1+len(Er[x])+30])))
            return ('left?',''.join(map(str,R[:30])))
    print((n,f),'prev',prev,'next',nxt,sim(L0,'C',R0,stop))
