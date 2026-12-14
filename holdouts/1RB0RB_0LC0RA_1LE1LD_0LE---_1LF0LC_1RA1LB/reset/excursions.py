import sys; sys.path.insert(0, __import__("os").path.dirname(__file__)); from kp import *
L=list(lines())
P=[(n,x,kparse(Lr,R),Lr,R) for n,x,Lr,R in L]
def dstr(ds): return ' '.join('%d%s'%(k,'abc'[v]) for k,v in ds)
def dlen(ds): return sum(2*k+4 for k,v in ds)
rows=[]
for i,(n,x,k,Ls,Rs) in enumerate(P):
    if not k or k[1]!=0 or not k[0] or k[0][-1][1]==0: continue
    ds,_,y=k
    j=i+1
    while j<len(P) and P[j][2] is None: j+=1
    if j>=len(P): break
    ds2,x2,y2=P[j][2]
    rows.append((ds,y,ds2,x2,y2,j-i))
import sys
for ds,y,ds2,x2,y2,b in rows[:int(sys.argv[1])]:
    print('%-40s y=%-5d -> %-40s x=%-5d y=%-3d  lenD %d->%d  x2+y2-y=%d'%(dstr(ds),y,dstr(ds2),x2,y2,dlen(ds),dlen(ds2),x2+y2-y))
