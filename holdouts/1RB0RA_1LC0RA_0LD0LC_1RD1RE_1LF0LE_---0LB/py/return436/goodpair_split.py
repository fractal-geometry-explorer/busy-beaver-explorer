import sys,threading
sys.setrecursionlimit(10**6); threading.stack_size(1024*1024*1024)
from ev import *
seed2=wma(putd(3,X(0,W1(D(0,X(0,W1(X(0,D(0,W1(W1(W1(NIL))))))))))))
def toks(w):
    out=[]
    while w[0]!='N': out.append(w[:-1]); w=w[-1]
    return out
def den(ts):
    out=[]
    for t in ts:
        if t[0]=='W0': out.append(0)
        elif t[0]=='W1': out.append(1)
        elif t[0]=='X': out+=[0,1]*(t[1]+1)
        else: out+=[0,1,1,1]*(t[1]+1)
    while out and out[-1]==0: out.pop()
    return out
def tr(n):
    a=toks(S(1<<60,n,seed)); b=toks(S(1<<60,n,seed2))
    i=0
    while i<min(len(a),len(b)) and a[i]==b[i]: i+=1
    da=den(a[i:]); db=den(b[i:])
    if len(db)!=len(da)+1: return False,''.join(map(str,da[-30:])),''.join(map(str,db[-30:]))
    j=0
    while j<len(da) and da[j]==db[j]: j+=1
    ok= db[j]==1 and db[j+1:]==da[j:]
    return ok,''.join(map(str,da[-30:])),''.join(map(str,db[-30:]))
def main():
    lo,hi=10**8,1995201408
    print(tr(lo)[0],tr(hi-1)[0])
    if tr(hi-1)[0]: lo=hi-1
    while hi-lo>1:
        m=(lo+hi)//2
        if tr(m)[0]: lo=m
        else: hi=m
    print('last tracked',lo,tr(lo)); print('first diverged',hi,tr(hi))
th=threading.Thread(target=main); th.start(); th.join()
