import sys, random; sys.path.insert(0,'.')
from vx import VX,M1
from fractions import Fraction as F
T={'o':'0110','i':'0010','D':'1100'}
R={'0110':'o','0010':'i','1100':'D','0000':'z'}
def parse(s):
    s=s.rstrip('0'); out=[]; k=0
    while k<len(s):
        w=s[k:k+4]
        if len(w)<4: w=w+'0'*(4-len(w))
        if w in R and R[w]!='z': out.append(R[w]); k+=4
        else:
            for wl in (3,):
                out.append('['+s[k:k+3]+']'); k+=3
    return ''.join(out)
def val(ts):
    w=0; v=F(0)
    for t in ts:
        if t=='D': w-=1
        else: v+= (1 if t=='i' else 0)*F(2)**w; w+=1
    return v,w
random.seed(1)
for _ in range(12):
    S=''.join(random.choice('oiD') for _ in range(random.randint(3,14)))
    y=VX(M1); y.t=[int(c) for c in '110'+''.join(T[c] for c in S)]; y.V(0,1)
    out=parse(''.join(map(str,y.t)))
    print(S.ljust(16),'->',out)
