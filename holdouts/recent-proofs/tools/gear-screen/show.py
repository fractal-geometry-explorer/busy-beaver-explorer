import sys
tm,qi,pre,steps,every=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5])
letters=sys.argv[6].split(',')
mir = len(sys.argv)>7
T={}
for i,g in enumerate(tm.split('_')):
  for b in (0,1):
    t=g[3*b:3*b+3]
    T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1)*(-1 if mir else 1),t[2])
tape={};pos=0;s='A';lo=hi=0;ev=0
pre=[int(c) for c in pre]; d=-1 if mir else 1
for t in range(steps):
  if s==qi and all(tape.get(pos-d*(len(pre)-i),0)==pre[i] for i in range(len(pre))):
    ev+=1
    if ev%every==0:
      end=hi if d==1 else lo
      w=''.join(str(tape.get(p,0)) for p in range(pos,end+d,d))
      # greedy parse
      out=[];i=0
      while i<len(w):
        for L in sorted(letters,key=len,reverse=True):
          if w.startswith(L,i): out.append(L); i+=len(L); break
        else: out.append('|'+w[i:]); break
      lw=''.join(str(tape.get(p,0)) for p in range(pos-d*len(pre)-d, (lo if d==1 else hi)-d, -d))[::-1]
      print(t, len(lw), ' '.join(out)[:300])
  b=tape.get(pos,0); tr=T[(s,b)]
  if tr is None: print('halt'); break
  tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]; lo=min(lo,pos); hi=max(hi,pos)
