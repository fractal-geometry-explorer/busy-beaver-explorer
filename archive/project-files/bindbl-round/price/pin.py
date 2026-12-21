# Log every P application: first token, and how many digit tokens remain in its suffix that are not "1 o" pairs.
import sys, collections, model
from model import *
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); first=collections.Counter(); margins=[]; cur=[10**9]
orig=model.applyP
def stoppers(t):
    # tokens P could die on: a 0 digit, or a 1 not followed by o
    n=0
    for i,x in enumerate(t):
        if x=='000': n+=1
        elif x=='010' and not (i+1<len(t) and t[i+1]=='01110'): n+=1
    return n
def P2(toks):
    first[toks[0] if toks[0] in LET else '['+toks[0]+']']+=1
    cur[0]=min(cur[0],stoppers(toks))
    o,ops,n=law('P',toks)
    return o+applyops(ops,toks[n:])
model.applyP=P2
N=int(sys.argv[1])
for r in range(N):
    cur[0]=10**9
    Z=P2(Z); Z=tok(''.join(Z).rstrip('0'))
    margins.append(cur[0])
print(first)
for w in range(0,N,max(1,N//10)): print(w, min(margins[w:w+N//10]))
