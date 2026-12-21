from tm10 import *
from pm import *
import sys
def S(items,a,b):
    s='1'
    for x in items:
        s+= '001' if x=='M' else dstr(x)
    return s+'10'*a+'000'+'10'*b
def go(items,a,b):
    s=S(items,a,b); r=run_to_K(s)
    out=show(best_parse(r[0])) if r[0] not in('HALT','TIMEOUT') else r
    print(show(best_parse(s)),'  ->  ',out)
# items MSB-first after the leading '1'
seg_opts=[[],[(1,4,5)],[(1,6,3),(1,4,5)]]
for above in [(0,5,6),(1,5,6),(0,0,3),(1,5,1),(0,5,1),(0,5,0)]:
  for seg in seg_opts:
    go(['M',(1,3,4),above,'M']+seg,3,3)
  print()
