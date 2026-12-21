# simulate the machine from blank to visit V, then trace the next few sweeps at pair granularity
import sys
M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB"
T={}
for i,q in enumerate("ABCDEF"):
  for b in (0,1):
    t=M[7*i+3*b:7*i+3*b+3]
    T[(q,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
V=int(sys.argv[1]); NS=int(sys.argv[2])
tp={}; h=0; s='A'; hi=0; vis=0; lo=0
traces=[]; cur=[]
while True:
  b=tp.get(h,0); tr=T[(s,b)]
  if tr is None: print("HALT"); break
  tp[h]=tr[0]; h+=tr[1]; s=tr[2]
  lo=min(lo,h)
  if vis>=V: cur.append((h,s))
  if h>hi:
    hi=h
    if s=='B':
      vis+=1
      if vis>V:
        traces.append(cur); cur=[]
        if len(traces)>=NS: break
for t in traces:
  # positions from start; print turning points
  pts=[]; d=0; prev=t[0][0]
  for (p,q) in t[1:]:
    nd=1 if p>prev else -1
    if nd!=d and d!=0: pts.append((prev-hi,q))
    d=nd; prev=p
  mn=min(p for p,q in t)
  print(len(t),"min",mn-hi,"turns",len(pts),pts[:40])
