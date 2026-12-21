import sys
M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB"
T={}
for i,q in enumerate("ABCDEF"):
  for b in (0,1):
    t=M[7*i+3*b:7*i+3*b+3]
    T[(q,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
V=int(sys.argv[1]); W0=int(sys.argv[2]); W1=int(sys.argv[3])
tp={}; h=0; s='A'; hi=0; vis=0
def show(h,s):
  return ''.join((('['+s+str(tp.get(p,0))+']') if p==h else str(tp.get(p,0))) for p in range(hi+W0,hi+W1))
while True:
  if vis==V and hi+W0<=h<hi+W1: print(show(h,s))
  b=tp.get(h,0); tr=T[(s,b)]
  tp[h]=tr[0]; h+=tr[1]; s=tr[2]
  if h>hi:
    hi=h
    if s=='B':
      vis+=1
      if vis>V: break
