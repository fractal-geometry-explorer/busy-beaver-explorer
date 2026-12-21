import sys, collections, time
sys.path.insert(0,'/tmp/odo/f05py'); sys.setrecursionlimit(100000)
import hybrid, frames, cf
m='1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---'
fr,fa,st=frames.info(m)
h=hybrid.Hybrid(fa)
C=collections.Counter(); ex=collections.defaultdict(list)
og=h.go
def reason(l):
    k=len(l)
    if l[0]%2==0: return 'b1even'
    if k>1 and l[0]<7: return 'b1small'
    if any(x%2 for x in l[1:]): return 'oddlater'
    if l[-1]<2: return 'lastsmall'
    for i in range(1,k-1):
        if l[i]<2+18*5**(i-1): return 'mid%d'%i
    return '?'
def go(l,t0,depth=0):
    l=tuple(l)
    if not cf.clean(l) and l not in h.memo:
        r=reason(l); C[(r,min(len(l),9))]+=1
        if len(ex[r])<5: ex[r].append(l[:6])
    return og(l,t0,depth)
h.go=go
t=time.time(); h.run(ord(st)-65,1e60); print(time.time()-t, h.stats)
for k,v in sorted(C.items(),key=lambda x:-x[1])[:30]: print(k,v)
for r in ex: print(r,ex[r])
