import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
from collections import defaultdict
best=defaultdict(lambda:None)
def upd(key,val,k):
    if best[key] is None or val<best[key][0]: best[key]=(val,k)
for k,lg in enumerate(L,1):
    if k<=int(sys.argv[1]) if len(sys.argv)>1 else False: continue
    R=runs(lg)
    lawJ=set()
    for n,Js in R:
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js))
        for i,J in enumerate(Js):
            if 4**n-J==uA[i] or 4*J+2*(n+1)-9==uB[i]: lawJ.add((n,J))
    for idx,(kd,b,a,info) in enumerate(lg):
        if kd=='over':
            n=b[0]; J=info[1]; lo=J-(2*n+5)
            cls='law' if (n,J) in lawJ else 'other'
            upd(('over-lowmargin',cls),lo,k)
        if kd=='odd':
            n,y=b; K=info
            upd(('odd K-(2n+5)', 'small-y' if y<10**6 else 'big-y'),K-(2*n+5),k)
        if kd=='tail':
            pass
for key,v in sorted(best.items(),key=str): print(key, v[0] if v[0]<10**12 else 'digits=%d'%len(str(v[0])), 'round',v[1])
