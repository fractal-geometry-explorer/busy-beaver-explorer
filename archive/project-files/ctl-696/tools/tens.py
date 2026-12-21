from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
prev=None
for i in range(200,len(L),1):
    T=tok(L[i][3]); n=len(T)
    D=[(n-k) for k in range(n) if T[k]=='10' and n-k>2]
    zeros=sum(1 for k in range(n) if T[k]=='0')
    s=(tuple(D))
    if s!=prev: print(i,L[i][0],'ntok',n,'zeros',zeros,'tens at dist',D)
    prev=s
