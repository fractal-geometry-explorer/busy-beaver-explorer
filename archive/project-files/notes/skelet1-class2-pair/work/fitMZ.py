from absrle import oracle,fmtI
from tparse import parse_tokens
for P in [[(1,1,3)],[(0,4,3)]]:
  for u in (3,5):
    for os in [[(1,4,3)],[(1,4,3),(1,3,5)],[(1,6,2),(1,4,3),(1,3,5)]]:
      for a,b in [(5,1),(4,3)]:
        st=(P+[(0,u,0),'M']+os,a,b); r=oracle(*st)
        print(fmtI(*st),'->',r if r=='HALT' else fmtI(*parse_tokens(r)))
