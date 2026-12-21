import sys, m2exec as m
N=float(sys.argv[1]); s=m.blank_start(); rows=[]
while s.steps<N:
    if m.drain(s): continue
    if any(s.bits):
        j=next(i for i,b in enumerate(s.bits) if b); i=next(i for i in range(j+1) if s.ys[i]==0)
        if i < len(s.ys)-4:
            nb=min(s.ys[t] for t in (i-1,i+1) if 0<=t<len(s.ys))
            if nb<10**4 and s.steps>1e20:
                rows.append((len(str(s.steps))-1,i,j,nb,s.bits[max(0,i-2):i+3],[int(y) for y in s.ys[max(0,i-2):i+3]],s.x)); print(rows[-1], flush=True)
    m.exceptional(s)

print(len(rows))
