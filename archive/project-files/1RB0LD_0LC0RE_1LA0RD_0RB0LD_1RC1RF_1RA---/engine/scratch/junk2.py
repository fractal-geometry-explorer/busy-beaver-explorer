import sys, collections
sys.path.insert(0,'/tmp/w/py')
from junk import reach_from
from lexplore import explore
from cparse import parse
C=collections.Counter()
for l in open(sys.argv[1]):
    x=l.split(); lo=int(x[2]); B=int(x[3]); tp=x[6]
    left=tp[:B-lo-1]; n=len(left)
    R,best=reach_from(left,0,0)
    if best>=n-4: continue
    # find i (largest) with state 0 such that skipping 1 cell '1' continues
    for i in sorted(R, reverse=True):
        if 0 in R[i] and left[n-i-1]=='1':
            R2,b2=reach_from(left,i+1,0)
            if b2>=n-4: break
    # nearest-first strings
    nf=left[::-1]
    ctxR=nf[i-16:i]; ctxL=nf[i+1:i+17]
    # parse right side regions (nearest the engine first) ending at i: get the last 3 regions before i
    c,regs=parse(left[n-i:], 'D0') if False else (None,None)
    C[(ctxR[-8:], ctxL[:8])]+=1
    print('e%-5d i=%-5d  ...%s [1] %s...   (nearest-first; engine on the left of this line)'%(len(x[1])-1,i,ctxR,ctxL))
print(C.most_common())
