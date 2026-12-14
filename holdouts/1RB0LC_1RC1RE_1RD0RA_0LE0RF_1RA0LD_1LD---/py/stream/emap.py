import sys
from tm import *
from lp import cleanleft
def E(T,Lds=(1,1,1),maxn=20000):
    # T: string starting with the D head cell '0'; core consumes it; right pass arrives as 111 A> T[1:]
    t=[0]*20+[1]*3
    for d in Lds: t+=[0]+[1]*(3*d+2)
    t+=[0,1,1,1]; p=len(t); t+=[int(c) for c in T[1:]]+[0]*200; st=0
    n=0; lastR=-100; base=len(Lds)
    while n<maxn:
        if p>=len(t)-60: t.extend([0]*1000)
        b=t[p]; x=TT[st][b]
        if x is None: return ("HALT",n)
        if st==3 and b==0 and t[p-1]==1 and 0<n-lastR<14:
            c=cleanleft(t,p)
            if c: return (c[1][len(Lds):] if list(c[1][:len(Lds)])==list(Lds) else ("LEFTCHG",c), "".join(map(str,t[p:])).rstrip("0"), n)
        w,mv,ns=x; t[p]=w;p+=mv;st=ns;n+=1
        if mv==1: lastR=n
        if p<22: return ("REACHED_LEFT",n)
    return ("MAX",)
if __name__=="__main__":
    T=sys.argv[1]
    for i in range(int(sys.argv[2])):
        r=E(T)
        print(r)
        if len(r)<3: break
        T=r[1]
