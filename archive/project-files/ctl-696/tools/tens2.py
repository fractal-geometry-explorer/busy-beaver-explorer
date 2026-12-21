from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
def comp(T): return ' '.join({'111':'x','110':'y'}.get(w,w) for w in T)
prev=()
for i in range(200,len(L)):
    T=tok(L[i][3]); n=len(T)
    D=[k for k in range(n) if T[k]=='10' and 2<n-k<n-30]
    s=tuple(n-k for k in D)
    if s!=prev:
        print(i,L[i][0],'dists',s)
        for k in D:
            j=k+1
            while T[j] not in('0','10'): j+=1
            print('    ',comp(T[k-3:j+1]), ' | gap len',j-k-1, '| next defect', T[j])
    prev=s
