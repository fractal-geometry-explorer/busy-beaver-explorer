"""Empirical call table of the letter positions of T45.  From a phase start t1 to t2: for every letter position k
of W (letters of the word at t1), every call into it: (content before, call state, sub-calls with answers,
return state, content after).  Prints the distinct events with counts."""
import sys, collections
from call import T
from parse import parse, fmt
S='ABCDEF'
t1,t2=int(sys.argv[1]),int(sys.argv[2])
tape=collections.defaultdict(int); pos=0; st=0
for t in range(t1):
    r=T[(st,tape[pos])]; tape[pos]=r[0]; pos+=r[1]; st=r[2]
hi=max(tape); i=pos+1
while tape[i]==1: i+=1
w0=i+1; W=''.join(str(tape[k]) for k in range(w0,hi+1)); L,rest=parse(W)
B=[w0]; x=w0
for j,_ in L: x+=2*j+2; B.append(x)
nk=len(L)
left={b:k for k,b in enumerate(B[:-1])}      # boundary -> position on its right
right={B[k+1]:k for k in range(nk)}          # boundary -> position on its left
active=[None]*nk
ev=collections.Counter(); seq=[[] for _ in range(nk)]
def content(k): return ''.join(str(tape[c]) for c in range(B[k],B[k+1]))
for t in range(t1,t2):
    r=T[(st,tape[pos])]; old=pos; c0=None
    if r[1]==1 and old+1 in left:
        k=left[old+1]; active[k]=[content(k),S[r[2]],[]]
    tape[pos]=r[0]; pos+=r[1]; st=r[2]
    if r[1]==1 and pos in right and active[right[pos]] is not None:
        active[right[pos]][2].append(S[st])
    if r[1]==-1 and old in right and active[right[old]] is not None:
        active[right[old]][2][-1]+=S[st]
    if r[1]==-1 and old in left:
        k=left[old]; a=active[k]
        if a: e=(a[0],a[1],' '.join(a[2]),S[st],content(k)); ev[(k,)+e]+=1; seq[k].append(e); active[k]=None
print('letters', fmt(L), '| end', rest)
agg=collections.Counter()
for (k,*e),c in ev.items(): agg[tuple(e)]+=c
for e,c in sorted(agg.items(), key=lambda x:(len(x[0][0]),x[0])):
    if c<1e18: print(f"{c:9d}  {e[0]:>10s} {e[1]}> [{e[2]}] <{e[3]} {e[4]}")
