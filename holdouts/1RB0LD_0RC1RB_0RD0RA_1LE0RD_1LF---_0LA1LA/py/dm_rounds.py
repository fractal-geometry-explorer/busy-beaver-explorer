# DeepMind's next for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA, and an accelerated round map; cross-check.
import sys
def nxt(s):
    b,k,c=s
    if b==0: return (3*k+3,0,c+2)
    if b==1:
        if c==0: return (7,2,18) if k==2 else None
        if c==1: return (7,2,18) if k==1 else None
        return (0,k+1,c-2)
    if c==0: return (b-2,0,3*k+5)
    if c==1: return (b-2,0,3*k+8)
    return (b-1,k+1,c-2)
def fast(s):
    """from (b,k,c) jump the inner loop b-=1,c-=2,k+=1 while b>=2 and c>=2"""
    b,k,c=s
    if b>=2 and c>=2:
        j=min(b-1,(c-2)//2+1)  # steps while b>=2 and c>=2
        b,k,c=b-j,k+j,c-2*j
    return nxt((b,k,c))
if __name__=="__main__":
    s=(4,0,11); t=(4,0,11); n=0
    seen=[]
    while n<2000:
        s=nxt(s); n+=1
        if s is None: print("halt",n); break
        if s[1]==0: seen.append(s)
    r=(4,0,11); out=[]
    while len(out)<len(seen):
        r=fast(r)
        if r[1]==0: out.append(r)
    print(seen==out, seen[:30])
