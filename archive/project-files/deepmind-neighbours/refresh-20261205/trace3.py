import sys
from rules import parse
tm=sys.argv[1]; T=parse(tm)
L=[x for p in ([1,1,0],[0],[1,1],[0],[1,1,1,0],[1,1,1,0,1,1,1,1,0],[1,0]) for x in p[::-1]]
pad=40; W=[9]*pad+L+[0]*400; h=pad+len(L); q='C'
for i in range(400):
    if q=='A' and W[h:h+22]==[0]*10+[1]*12:
        s=''.join('.' if x==9 else str(x) for x in W); print(i,'A at',h-pad, s[pad-3:h]+'|'+s[h:].rstrip('0'))
    b=W[h]
    if b==9: print('reads l at step',i,'state',q, 'h',h-pad); break
    t=T[(q,b)]
    W[h]=t[0]; h+=t[1]; q=t[2]
