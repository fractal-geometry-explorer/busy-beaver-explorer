import sys, time, collections; sys.path.insert(0,'py')
from counter import *
start=sys.argv[1]; secs=float(sys.argv[2]); W=int(sys.argv[3])
st,s0,k0=first_K(start)
def abst(n): return '' if n==0 else ('a' if n==1 else 'A')
def toks(state):
    t=build(*state); out=[]
    for w,n in t:
        out.append(('B'+abst(n)) if w=='10' else w*n)
    return ['^']+out+['$']
seen=collections.Counter(); first={}
t0=time.time(); cnt=[0]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    tk=toks(state)
    for i in range(len(tk)-W+1):
        w=' '.join(tk[i:i+W])
        if w not in seen: first[w]=cnt[0]
        seen[w]+=1
    return time.time()-t0<secs
drive(st,s0,k0,log)
print('specials',cnt[0],'windows',len(seen))
late=[w for w in seen if first[w]>cnt[0]//10]
print('first seen after 10% of run:',len(late))
for w in sorted(seen,key=lambda w:first[w]): print(first[w],seen[w],w)
