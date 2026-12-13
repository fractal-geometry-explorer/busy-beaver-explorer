import sys
tm,steps,every=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
T={}
for i,g in enumerate(tm.split('_')):
  for b in (0,1):
    t=g[3*b:3*b+3]
    T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1),t[2])
tape={};pos=0;s='A';lo=hi=0
for t in range(steps):
  if t%every==0:
    print(t, ''.join(('['+s+']' if p==pos else '')+str(tape.get(p,0)) for p in range(lo,hi+1)))
  b=tape.get(pos,0); tr=T[(s,b)]
  if tr is None: print('halt'); break
  tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; lo=min(lo,pos); hi=max(hi,pos)
