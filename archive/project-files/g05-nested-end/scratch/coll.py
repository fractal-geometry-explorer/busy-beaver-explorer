import random,re,sys
from tm import *
from lp import runlp
from collections import Counter
random.seed(int(sys.argv[1]))
C=Counter(); H=0
tokre=re.compile(r"(?:0|10)+")
def cb(n,c,t,p,st):
    global H
    if c is None: H+=1; return "stop"
    T="".join(map(str,t[p:p+3000])).rstrip("0")
    # decompose: odd pieces between (0|10)* stretches
    rest=tokre.sub("_",T)
    C[rest[:40]]+=1
for trial in range(int(sys.argv[2])):
    j=random.randint(0,4); m=random.randint(1,10)
    ds=[random.choice([1,1,3])]+[random.choice([1,1,1,3,5,7,9]) for _ in range(m-1)]
    t,p,st=build(6*j+6,ds)
    runlp(t,p,st,int(sys.argv[3]),cb)
print("halts",H)
for k,c in C.most_common(40): print(c,k)
