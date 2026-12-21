from absrle import *
from absm import normalize
for P in [[],[(1,1,1)],[(1,5,4)],[(0,5,4)],[(1,5,4),(1,1,1)],[(0,3,3),(1,5,4)]]:
  for V in (1,2,13):
    for os in [[],[(1,4,5)]]:
      st=(P+[(1,1,V),'M']+os,3,3)
      real=oracle(*st)
      # hypothesis
      if P and P[-1][0]==1:
          P2=P[:-1]+[(0,P[-1][1],P[-1][2])]
      else: P2=None
      ok='?'
      if P2 is not None:
          hyp=normalize(P2+[(0,V,0)]+[(0,u,v-1) for k,u,v in os],4,5)
          ok= real==toks(*hyp)
      print(fmtI(*st),'->',rtoks(real) if real!='HALT' else 'HALT','  hyp:',ok)
