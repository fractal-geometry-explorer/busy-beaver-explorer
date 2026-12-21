import sys, collections
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools.stopmacro import StopMacro
M=sys.argv[1]; sm=StopMacro(M, exclude00=M.endswith('1RA0RE'))
n,L,R=sm.first_stop(); c=collections.Counter(); c2=collections.Counter()
while n<float(sys.argv[2]):
    L,R,st,key=sm.step(L,R); n+=st
    if not L or L[-1]==0:
        c[(len(L)==0, min(R[0],12))]+=1
        if R[0]<12: c2[(''.join(map(str,L[-6:])),R[0], tuple(min(x,9) for x in R[1:3]))]+=1
print(sorted(c.items()))
for k,v in c2.most_common(15): print(v,k)
