from absrle import *
for P in [[],[(1,5,4)],[(0,5,4)],[(1,1,0),'M'],[(1,5,4),'M']]:
  for u in (1,3,13):
    for os in [[],[(1,4,5)]]:
      st=(P+[(0,u,0)]+os,3,3)
      real=oracle(*st)
      print(fmtI(*st),'->',rtoks(real) if real!='HALT' else 'HALT')
