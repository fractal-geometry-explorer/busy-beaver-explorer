exec(open('exact.py').read())
import sys, random, re
from collections import Counter
random.seed(int(sys.argv[1])); n=int(sys.argv[2])
X=enc('[1100] [0100] [0101] 1^6 2 [0111] [0111] [0111] [0111] '+'[0110] '*10)
shapes=Counter()
def farshape(s):
    i=3
    while i<len(s) and s[i].startswith('1'): i+=1
    far=s[i:]
    # compress zero runs
    out=[];j=0
    while j<len(far):
        if far[j]=='[0110]':
            k=j
            while k<len(far) and far[k]=='[0110]': k+=1
            out.append('Z'); j=k
        else: out.append(far[j]); j+=1
    # abstract block digits
    out2=[]
    for t in out: out2.append('b' if t in ('[0111]','2*','1*') else t)
    return ' '.join(out2)
for i in range(n):
    s=show(X).split()
    near=s[3:]
    # inject a defect if region before junction is all 1s and random
    if random.random()<0.01 and near[0].startswith('1^') and int(near[0][2:])>=4:
        k=int(near[0][2:])
        X=enc(' '.join(s[:3])+' 2 0 1^%d '%(k-2)+' '.join(near[1:]))
    r=sendx(4,X)
    if r[0]!='ok': print('FAIL',i,show(X)); break
    X=r[1]
    shapes[farshape(show(X).split())]+=1
for k,v in shapes.most_common(40): print(v,k)
print(show(X)[:200])
