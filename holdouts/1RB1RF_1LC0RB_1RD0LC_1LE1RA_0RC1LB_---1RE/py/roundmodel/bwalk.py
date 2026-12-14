import model, sys
from model import *
R=[0]; best={}
orig=model.law
def law2(op,toks):
  r=orig(op,toks)
  if op=='P':
    L=len(toks)
    if R[0] not in best or L<best[R[0]]: best[R[0]]=L
  return r
model.law=law2
def B(Z):
  j=len(Z)-1
  while j>0 and Z[j-1] in ('000','010'): j-=1
  return Z[j:-1]
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:]); N=int(sys.argv[1])
f=open('bwalk.txt','w')
for r in range(N):
  R[0]=r; b0=len(B(Z)); L=len(Z)
  Z=model.applyP(Z); Z=tok(''.join(Z).rstrip('0'))
  # pen = digits of B that P went past (>=0), margin = tokens left beyond P's deepest call
  print(r,L,b0,len(B(Z)),best[r],file=f,flush=True)
