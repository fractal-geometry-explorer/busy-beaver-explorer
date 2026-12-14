# left-pass starts: D reads 0 with a 1 on its left, within 12 steps of a right move; print the right side T
import sys,random,re
from tm import *
def cleanleft(t,p):
    s="".join(map(str,t[:p])).lstrip("0")
    parts=s.split("0")
    if any(len(q)==0 for q in parts): return None
    r=len(parts[0]); ds=[]
    for q in parts[1:]:
        L=len(q)
        if (L-2)%3: return None
        ds.append((L-2)//3)
    return r,ds
def runlp(t,p,st,maxn,cb):
    n=0; lastR=-100
    while n<maxn:
        if p<60: t[:0]=[0]*1000; p+=1000
        if p>=len(t)-60: t.extend([0]*1000)
        b=t[p]; x=TT[st][b]
        if x is None: cb(n,None,t,p,st); return "HALT"
        if st==3 and b==0 and t[p-1]==1 and n-lastR<14 and n-lastR>0:
            c=cleanleft(t,p)
            if c and cb(n,c,t,p,st)=="stop": return "STOP"
        w,mv,ns=x; t[p]=w;p+=mv;st=ns;n+=1
        if mv==1: lastR=n
    return "MAX"
def rside(t,p):
    return "".join(map(str,t[p:])).rstrip("0")
if __name__=="__main__":
    r=int(sys.argv[1]); ds=list(map(int,sys.argv[2].split(","))); end=sys.argv[3] if len(sys.argv)>3 else "P"
    t,p,st=build(r,ds,end)
    def cb(n,c,t,p,st):
        if c is None: print("HALT",n); return
        print(n,c[0],c[1],rside(t,p))
    runlp(t,p,st,int(sys.argv[4]) if len(sys.argv)>4 else 10**6,cb)
