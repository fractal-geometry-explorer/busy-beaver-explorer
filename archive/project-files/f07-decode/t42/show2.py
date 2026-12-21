from bacc2 import *
import sys, itertools
def name(w):
    s=''.join(map(str,w))
    return s
def fmt(S, side):
    out=[]
    for w,n in reversed(S.r):   # nearest first
        out.append((name(w) if len(w)>1 else str(w[0]))+(f'^{n}' if n>1 else ''))
    # group singles
    res=[];buf=''
    for o in out:
        if len(o)==1: buf+=o
        else:
            if buf: res.append('<'+buf+'>'); buf=''
            res.append(o)
    if buf: res.append('<'+buf+'>')
    return ' '.join(res)
r=run(int(float(sys.argv[1])))
print('t',r[1],'state','ABCDEF'[r[4]])
print('L (nearest first):',fmt(r[2],-1)[:int(sys.argv[2])]); print('R (nearest first):',fmt(r[3],1)[:int(sys.argv[2])])
