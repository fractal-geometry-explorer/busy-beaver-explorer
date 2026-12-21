from mutlib import *
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
i=3874; s=L[i][3]; st=ord(L[i][1])-65; T=tok(s)
U=T[:]; U[1302]='111'; U[1305]='110'; U[1307]='110'
def show(x):
    t=tok(x)
    if t is None: return 'UNPARSE'
    return ' '.join({'111':'x','110':'y'}.get(w,w) for w in t[-60:])
for name,V in (('orig',T),('mut',U)):
    x,sx=''.join(V)+'1',st
    print(name)
    for e in range(60):
        r,sx2=epoch(x,sx)
        if r=='HALT': print(' HALT at epoch',e); break
        if e>=0: print('%2d'%e, show(r).rjust(150))
        x,sx=r,sx2
