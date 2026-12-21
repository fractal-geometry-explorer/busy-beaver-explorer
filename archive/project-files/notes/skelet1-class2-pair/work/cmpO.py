import itertools
from tm10 import *
def Oz(t,u):
    if not t: return [(0,0,u)]
    (a,b),t2=t[0],t[1:]
    return [(0,b,u)]+Oz(t2,a+1)
def Oout(os,A):
    (u,v),t=os[0],os[1:]
    return [(1,v+1,A)]+Oz(t,u+1)
# Oout lists are LSB-first? In Coq, ds lists are LSB first, os from map1 os is LSB first.
bad=[];good=0
R=range(0,4)
for n in (1,2,3):
  for os in itertools.product([(x,y) for x in R for y in R],repeat=n):
    ds=[(1,x+1,y+1) for x,y in os]; a,b=3,3
    r=run_to_K(Kstr(ds,a,b))
    if r[0]!=Kstr(Oout(list(os),a),b+3,1): bad.append(os)
    else: good+=1
print('O fail',len(bad),'good',good)
from collections import Counter
print(Counter(tuple(x==0 for x,y in os) for os in bad).most_common(12))
