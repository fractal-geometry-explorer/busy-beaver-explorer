import sys
from parse import tokL, tokR, rle
W={'A':{0:(1,1,'B')},'B':{0:(0,1,'C'),1:(0,-1,'F')},'C':{0:(1,-1,'D'),1:(0,1,'E')},'D':{0:(1,1,'C'),1:(0,-1,'B')},'E':{0:(1,1,'D'),1:(1,1,'A')},'F':{0:(1,-1,'B'),1:(0,-1,'C')}}
def run(left, st, right, maxs=10**6, minspan=30):
    t=[int(c) for c in left+right]; h=len(left); pad=200
    t=[0]*pad+t+[0]*pad; h+=pad
    lastd=None; seg_start=h; out=[]
    for i in range(maxs):
        if h<5 or h>len(t)-5: break
        r=t[h]
        if r not in W[st]: out.append(('HALT',i)); break
        w,d,s=W[st][r]; t[h]=w
        if d!=lastd:
            if lastd is not None and abs(h-seg_start)>=minspan:
                out.append((i,st,h))
            seg_start=h; lastd=d
        h+=d; st=s
    return out,t
if __name__=='__main__':
    pass
