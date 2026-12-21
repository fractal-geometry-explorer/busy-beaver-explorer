import sys,re
# input: defects.py output lines (A-records only). Abstract: the prefix of the defect list up to (and including) the
# NPREF-th "big" entry (>=BIG) plus K following entries; big numbers replaced by 'N'. Report the sequence of shapes.
P=int(sys.argv[4]) if len(sys.argv)>4 else 16
BIG=int(sys.argv[1]); NBIG=int(sys.argv[2]); K=int(sys.argv[3])
shapes=[];vals=[]
for line in sys.stdin:
    p=line.split()[3:]
    out=[];nb=0;v=[];i=0
    while i<len(p):
        x=p[i]; n=int(x[:-1]); 
        if n>=BIG: nb+=1; out.append('N'+x[-1]); v.append(n)
        else: out.append(x)
        i+=1
        if nb==NBIG: break
    out+=p[i:i+K]
    shapes.append(' '.join(out)); vals.append(v)
# find period
from collections import Counter
print("distinct shapes:",len(set(shapes)))
for per in range(1,1025):
    bad=sum(1 for j in range(per,len(shapes)) if shapes[j]!=shapes[j-per])
    if bad==0: print("period",per); break
    if per in (16,32,64,128,256): print("per",per,"mismatches",bad,"of",len(shapes)-per)
# increments over period 16
inc=Counter(tuple(b-a for a,b in zip(vals[j-P],vals[j])) for j in range(P,len(vals)) if len(vals[j])==len(vals[j-P]))
print(inc.most_common(5))
