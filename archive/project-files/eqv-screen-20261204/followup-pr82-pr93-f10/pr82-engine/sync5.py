from ds import parse
import sys, collections
P='1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---'
O='1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA'
N=int(sys.argv[1]); A=int(sys.argv[2]); B=int(sys.argv[3])
L=6000; off=3000
def trace(M,N,ks):
    t=parse(M); tape=bytearray(L); p=off; q='A'; out={}
    for i in range(N):
        s=tape[p]; tr=t[(q,s)]
        if tr is None: break
        tape[p]=tr[0]; p+=tr[1]; q=tr[2]
        for k in ks:
            key=hash((p,bytes(tape[:p-A]),bytes(tape[p+B+k:].rstrip(b'\0'))))
            loc=''.join('.1'[x] for x in tape[p-A:p])+'['+q+']'+''.join('.1'[x] for x in tape[p:p+B+k])
            out.setdefault(key,(i+1,q,p-off,k,loc))
    return out
a=trace(P,N,[0]); b=trace(O,int(N*1.6),range(-3,4))
common=sorted((a[k],b[k]) for k in a if k in b)
print(len(common))
c=collections.Counter((x[4],y[4]) for x,y in common)
for k,v in c.most_common(50): print(v,k)
far=[(x,y) for x,y in common if x[2]<60]
print('far',len(far)); 
for x,y in far[:30]: print(x,y)
