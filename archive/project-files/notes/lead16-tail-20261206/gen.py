import sys, itertools, pickle
import os
TM=os.environ.get("TMN","1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---")
def parse(s):
  T={}
  for i,blk in enumerate(s.split('_')):
    for r in range(2):
      t=blk[3*r:3*r+3]
      T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
  return T
T=parse(TM)
M={'000':'.','001':'b','100':'a','101':'X'}
R={v:k for k,v in M.items()}
class Ctx:
  def __init__(s, dumpfile, tailoff, stopdelta=-2):
    st,h,tape=open(dumpfile).read().split()
    s.h0=int(h); s.TB=s.h0+tailoff; s.left=bytes(int(c) for c in tape[:s.TB]); s.stop=s.h0+stopdelta
    s.tail0=tape[s.TB:]
  def g(s, tail, maxsteps=10**6):
    tape=bytearray(s.left)+bytearray(int(c) for c in tail)+bytearray(3000)
    h=s.h0; st=5; steps=0
    while steps<maxsteps:
      tr=T[(st,tape[h])]
      if tr is None: return ('HALT',steps,h)
      w,d,ns=tr; tape[h]=w; h+=d; st=ns; steps+=1
      if st==5 and h==s.stop: break
      if h<s.stop-200: return ('LEFT',steps,h)
    else: return ('TIMEOUT',)
    o=''.join(map(str,tape[s.TB:])).rstrip('0')
    n=max(len(o),len(tail)); n+=(-n)%3
    return (o.ljust(n,'0'),)
def sym(s,off=0): return s[:off]+'|'+''.join(M.get(s[i:i+3],'?') for i in range(off,len(s)-2,3))
def table(ctx,L,lead=''):
  tab={}
  for n in range(0,L+1):
    for t in itertools.product('.Xab',repeat=n):
      t=''.join(t)+'....'
      r=ctx.g(lead+''.join(R[c] for c in t))
      tab[t]=r if len(r)>1 else r[0]
  return tab
