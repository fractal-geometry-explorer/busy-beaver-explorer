import sys, random
from tab import run
from canon import canon
random.seed(int(sys.argv[1]))
s=canon([(random.choice([0,2,2,3,4,5,6]),random.choice([0,1,2,3,4,5,6,9])) for _ in range(int(sys.argv[2]))]); r=[]
for i in range(int(sys.argv[3])):
    o=run([(s,r)])[0]
    if isinstance(o,str): print(o); break
    s,r=o
    if r or i%1==0: print(i, s[:6], '...' if len(s)>6 else '', r)
