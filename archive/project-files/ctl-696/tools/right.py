from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
def comp(T): return ' '.join({'111':'x','110':'y'}.get(w,w) for w in T)
prev=None
for i in range(200,len(L)):
    T=tok(L[i][3]); r=comp(T[-45:])
    if r!=prev: print(i, L[i][0], r.rjust(140))
    prev=r
