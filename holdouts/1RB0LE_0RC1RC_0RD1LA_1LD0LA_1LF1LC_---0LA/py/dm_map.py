# DeepMind's next for 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA (copied from lean/DeepMindMap.lean) + accelerated version.
def nxt(s):
    t=s[0]
    if t=='D1':
        a,b,d=s[1:]
        if a==0 and b==0: return ('D1',0,0,d+1)
        if a==0: return ('D1',1,b-1,d+2)
        return ('B',a-1,0,b,d)
    if t=='D0':
        a,b,d=s[1:]
        if d==0:
            if a==0: return ('D1',0,0,1) if b==0 else ('D1',1,b-1,2)
            return ('B',a-1,0,b,0)
        if d==1:
            if b==0: return ('D0',0,0,4) if a==0 else ('B',a,0,0,0)
            return ('D1',a+2,b-1,3)
        if d==2:
            return ('D1',1,b,2) if a==0 else ('B',a-1,0,b+1,0)
        return ('D0',a+2,b,d-2)
    if t=='H':
        a,b,m=s[1:]
        if m==0:
            if a==0: return None
            a-=1; return ('D1',1 if a==0 else a+1,b+1,5)
        if m==1: return ('D1',a+2,b+1,2)
        m-=2
        if a==0: return None
        a-=1
        if a==0:
            if m==0: return ('D1',2,b+2,3)
            if m==1: return ('D1',1,b+3,2)
            return ('D0',2,b+3,m-1)
        return ('H',a-1,b+2,m)
    if t=='B':
        a,k,b,d=s[1:]
        if b>0: return ('B',a,k+1,b-1,d+2)
        if k==0:
            if a==0: return ('D0',0,0,d+4)
            if a==1: return None
            if a==2: return ('D1',1,2,2) if d==0 else ('D0',2,2,d)
            return ('H',a-3,1,d+1)
        return ('A_pos',a,k-1,0,d+3)
    if t=='A_zero':
        a,q,m=s[1:]; return ('D1',a+2,q,m)
    if t=='A_pos':
        a,k,q,m=s[1:]
        if k==0:
            if a==0: return None
            a-=1; return ('D1',1 if a==0 else a+1,q,m+2)
        if k==1:
            if a==0: return ('D1',1,q,m)
            return ('A_pos',a-1,q,0,m+2*q+3)
        if k==2: return ('A_zero',a,q,m)
        return ('A_pos',a,k-3,q+1,m)
def fast(s):
    t=s[0]
    if t=='D0' and s[3]>=3:
        a,b,d=s[1:]; n=(d-1)//2; return ('D0',a+2*n,b,d-2*n)
    if t=='H' and s[1]>=2 and s[3]>=2:
        a,b,m=s[1:]; n=min(a//2,m//2)
        # each H step needs a>=2 (a-1>=1) and m>=2
        return ('H',a-2*n,b+2*n,m-2*n) if n>0 else nxt(s)
    if t=='B' and s[3]>0:
        a,k,b,d=s[1:]; return ('B',a,k+b,0,d+2*b)
    if t=='A_pos' and s[2]>=3:
        a,k,q,m=s[1:]; n=k//3; return ('A_pos',a,k-3*n,q+n,m)
    return nxt(s)
if __name__=="__main__":
    import sys
    s=('D0',0,0,4); r=('D0',0,0,4); A=[];B=[]
    for i in range(20000):
        s=nxt(s)
        if s is None: break
        if s[0]=='D1': A.append(s)
    while len(B)<len(A):
        r=fast(r)
        if r[0]=='D1': B.append(r)
    print(A==B, len(A)); print(A[:40])
