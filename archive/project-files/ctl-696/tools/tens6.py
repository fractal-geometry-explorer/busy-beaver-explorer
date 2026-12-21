from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
def comp(T): return ' '.join({'111':'x','110':'y'}.get(w,w) for w in T)
prev=None
for i in range(1925,2230):
    T=tok(L[i][3]); n=len(T)
    D=[k for k in range(n) if T[k]=='10' and 2<n-k<n-30]
    for k in D:
        j=k+1
        while T[j] not in('0','10'): j+=1
        s='%d d=%d  %s  [10]  %s  | %s'%(i,n-k,comp(T[k-6:k]),comp(T[k+1:j]),comp(T[j:]))
        if s.split(None,1)[1]!=prev: print(s)
        prev=s.split(None,1)[1]
