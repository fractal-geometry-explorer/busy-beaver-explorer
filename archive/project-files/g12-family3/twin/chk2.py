import sys
from build2 import *
exec(open('ochk.py').read().split("D=[[1,7]")[0])
D,A=build(True)
n=len(D)
def dl(q,s):
  for c in s: q=D[q][int(c)]
  return q
print('states',n,'start 11 acc',dl(0,'11') in A)
Cl=check(D,A,[(0,D[0][0])])
