from absrle import *
for P in [[],[(1,5,4)],[(0,5,4)]]:
  for X in [(1,2,1),(1,3,4),(1,6,2)]:
    for os in [[],[(1,4,5)]]:
      st=(P+[X,'M']+os,3,3)
      real=oracle(*st)
      print(fmtI(*st),'->',rtoks(real) if real!='HALT' else 'HALT')
