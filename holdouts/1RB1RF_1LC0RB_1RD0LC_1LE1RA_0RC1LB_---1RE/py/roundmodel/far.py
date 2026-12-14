import sys,time
from model import *
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:]); r=0; t0=time.time()
N=int(sys.argv[1])
frag=set()
while r<N:
  try: Z=applyP(Z)
  except Halt as e: print('HALT at round',r,e); break
  Z=tok(''.join(Z).rstrip('0')) # renormalize
  r+=1
  for x in Z[:-1]:
    if x not in LET: frag.add(x)
  if r%500==0: print(r,len(Z),len(memo),sorted(frag)[:20],round(time.time()-t0),flush=True)
print('done',r,len(Z),''.join(Z)[-120:])
