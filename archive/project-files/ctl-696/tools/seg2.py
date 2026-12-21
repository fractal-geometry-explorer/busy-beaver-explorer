from mutlib import *
from collections import Counter
b={'111':0,'110':1}
def segs(T):
    out=[];cur=[];left=None
    for t in T:
        if t in b: cur.append(b[t])
        else: out.append((left,cur)); cur=[]; left=t
    out.append((left,cur)); return out
C=Counter(); prev=None
for line in open('lo1.txt'):
    T=tok(line.split()[3])
    if T is None: continue
    S=segs(T)
    if prev and S!=prev and len(S)==len(prev):
        for (l0,a),(l1,c) in zip(prev[::-1][1:-1],S[::-1][1:-1]):
            if l0!=l1 or not a or a==c: continue
            C['changed',l0]+=1
            for cin in (0,1):
                p=[];q=cin
                for w in a: p.append(q^w); q=w
                if c[:len(a)]==p[:len(c)] : C[(l0,'cin',cin, 'same' if a==c else 'chg')]+=1
            if a==c: C[(l0,'unchanged')]+=1
        C['pairs']+=1
    prev=S
for k,v in sorted(C.items(),key=str): print(k,v)
