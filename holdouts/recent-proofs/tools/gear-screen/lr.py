import sys
tm,steps,qi,every=sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
letters=sys.argv[5].split(',')
T={}
for i,g in enumerate(tm.split('_')):
  for b in (0,1):
    t=g[3*b:3*b+3]
    T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1),t[2])
tape={};pos=0;s='A';lo=hi=0;ev=0;minpos=None
for t in range(steps):
  if s==qi:
    ev+=1
    if ev%every==0:
      w=''.join(str(tape.get(p,0)) for p in range(pos,hi+1))
      out=[];i=0
      while i<len(w):
        for L in sorted(letters,key=len,reverse=True):
          if w.startswith(L,i): out.append(L); i+=len(L); break
        else: out.append('|'+w[i:]); break
      lw=''.join(str(tape.get(p,0)) for p in range(lo,pos))
      print(t, lw[-60:], '#', ' '.join(out)[:200])
  b=tape.get(pos,0); tr=T[(s,b)]
  if tr is None: print('halt',t); break
  tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; lo=min(lo,pos); hi=max(hi,pos)
