import itertools, sys
exec(open('sym.py').read().split('NMAX=')[0])
def junkset(l,toks,nmax):
    J=[]
    for n in range(1,nmax+1):
        t,P=tape(l,toks); q=pas(t,0,n)
        if q==('stop',P-1): J.append((n,t))
    return J
def danger(t,nmax):
    for l2 in ('0','10','00'):
        for n2 in range(1,nmax+1):
            q=pas(list(LS[l2])+t[:],0,n2)
            if q[0]=='111': return (l2,n2)
    return None
L=int(sys.argv[1])
for k in range(0,L+1):
  for w in itertools.product('AB',repeat=k):
    for l in ('10','00','0'):
      toks=['D']+list(w); nmax=2**(k+3)
      J=junkset(l,toks,nmax)
      if not J: continue
      D=[n for n,t in J if danger(t,2**(k+4))]
      js=[n for n,_ in J]
      print(f"{l:>2}|D{''.join(w):<10} junk n in {min(js)}..{max(js)} ({len(js)})  dangerous {D}")
