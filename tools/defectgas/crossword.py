# usage: crossword.py MACHINE L|R WORD : a lone head crosses WORD in background 10 from each side, every state and phase;
# prints what WORD becomes (window of 8 cells either side), whether the head passes or is sent back, and its exit state
import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tm import parse; from ptable import travel_sets, embed
M,dirc,w=sys.argv[1],sys.argv[2],sys.argv[3]
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
TR,TL=travel_sets(T); L=len(w); out=[]
for d in (1,-1):
  for j in range(4):
    for s in range(6):
      t=embed(w,400); x=(-30-j) if d==1 else L+29+j
      if (s,t[x]) not in (TR if d==1 else TL): continue
      p=x; st=s; res=None
      for n in range(20000):
        tr=T[(st,t[p])]
        if tr is None: res='HALT'; break
        a,dd,ns=tr; t[p]=a; p+=dd; st=ns
        if p<-45 or p>L+44:
          if (p>L and d==1) or (p<0 and d==-1): res='passes'
          else: res='sent back'
          break
      win=''.join(str(t[i]) for i in range(-8,L+8)); bgw=''.join(str(embed(w,400)[i]) for i in range(-8,L+8))
      out.append(('from left' if d==1 else 'from right','ABCDEF'[s],j,res,'ABCDEF'[st],win))
print('before            ',''.join(str(embed(w,400)[i]) for i in range(-8,L+8)))
for o in out: print(*o)
