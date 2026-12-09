"""One sweep of 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB at the level of pairs.

The tape at a visit, left to right:  0^inf  R  P_k (01011101)^n  B>0 ,  where R is a string of pairs (x,1)
(a = 01, b = 11), given here as the list of bits x with R[0] the pair nearest the block, and P_k the last k pairs of
the block word (k = 0..3, the phase).  `sweep(R, k)` runs the machine for one sweep and returns the new R (same
length; the block has one pair more, the phase is k+1 mod 4, and the block is checked to be restored).  The block
length n does not matter (Lean: `sweep` in lean/Macro.lean).
"""
M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB"
T={}
for i,q in enumerate("ABCDEF"):
  for b in (0,1):
    t=M[7*i+3*b:7*i+3*b+3]
    T[(q,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
WL=[0,1,0,0]  # block pair bits read leftwards from the head: a b a a
def build(bits,k,n=3):
  # left->right list of cells
  cells=[]
  for x in reversed(bits): cells+= [x,1]
  blk=[]  # leftwards from head: n words then k pairs
  seq=[WL[j%4] for j in range(4*n+k)]
  for x in reversed(seq): blk+=[x,1]
  return cells+blk
def sweep(bits,k,n=3,maxsteps=10**6):
  cells=build(bits,k,n); off=40
  tp=[0]*off+cells+[0]*4; h=off+len(cells); s='B'; hi=h; lo=h
  st=0
  while True:
    b=tp[h]; tr=T[(s,b)]
    if tr is None: return ('HALT',None,st)
    tp[h]=tr[0]; h+=tr[1]; s=tr[2]; st+=1; lo=min(lo,h)
    if h<2: return ('FAREND',None,st)
    if h>=len(tp): tp.append(0)
    if h>hi and s=='B':
      break
  # parse back: cells left->right from off to h-1
  c=tp[off:h]
  if len(c)!=len(cells)+2: return ('LEN',c,st)
  out=[]; 
  for i in range(0,len(c),2):
    if c[i+1]!=1: return ('PAIR',c,st)
    out.append(c[i])
  out=out[::-1]  # nearest block first
  # out = new block (n words + k+1 pairs) then R
  m=4*n+k+1
  blk=out[:m]; R=out[m:]
  ok= blk==[WL[j%4] for j in range(m)]
  return ('OK' if ok else 'BLK', R, st, (lo-off)//2)
if __name__=="__main__":
  import random,sys
  random.seed(1)
  for k in range(4):
    for t in range(6):
      bits=[random.randint(0,1) for _ in range(12)]+[1,0,0,0]*6
      r=sweep(bits,k)
      print(k,''.join(map(str,bits[:16])),'->',r[0],''.join(map(str,r[1][:16])) if r[1] else '', r[2])
