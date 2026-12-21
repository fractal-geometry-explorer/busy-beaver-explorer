# Symbolic batched evaluator: tape = c (concrete list) ++ T[k] (symbolic).
# Mirrors the planned Lean `ev`. T[k]->T[k+1] one visit for k<N1 and N1<k<N1+1+N2;
# U step: V(110 ++ T[N1]) = 1100 ++ T[N1+1].
N1=2047; N2=253952
class Fail(Exception): pass
def ev(n,c,k,depth=0):
    """n visits at the head of c ++ T[k]. returns (c',k')."""
    c=list(c)
    if n==0: return c,k
    L=len(c)
    def has(w): return L>=len(w) and c[:len(w)]==list(w)
    if L==0:
        if k+n<=N1 or (k>N1 and k+n<=N1+1+N2): return [],k+n
        raise Fail('tail range %d %d'%(k,n))
    if c==[1,1,0] and k==N1:
        return ev(n-1,[1,1,0,0],N1+1)
    # dispatch needs cells; if not available -> fail
    if c[0]==1:
        if L<4: raise Fail('short1 %s k=%d'%(c,k))
        if c[:4]==[1,1,0,0]:
            r,k2=ev(2*n,c[4:],k); return [1,1,0,0]+r,k2
        if L<7: raise Fail('short7 %s'%c)
        if c[:7]==[1,1,0,1,1,0,0]:
            s1,k1=ev(1,c[7:],k)
            s2,k2=ev(1,[1,1,0]+s1,k1)
            return ev(n-1,[1,1,0,0]+s2,k2)
        raise Fail('halt %s'%c[:12])
    if L<2: raise Fail('short2 %s k=%d'%(c,k))
    if c[1]==1:
        if L>=4 and c[:4]==[0,1,1,0]:
            r,k2=ev(n//2,c[4:],k); return ([0,0,1,0] if n%2 else [0,1,1,0])+r,k2
        return ev(n-1,[0,0]+c[2:],k)
    if L<3: raise Fail('short3 %s k=%d'%(c,k))
    if c[2]==0: return ev(n-1,[0,1,1]+c[3:],k)
    if L<4: raise Fail('short4 %s k=%d'%(c,k))
    if c[3]==0:
        r,k2=ev((n+1)//2,c[4:],k); return ([0,1,1,0] if n%2 else [0,0,1,0])+r,k2
    if L<5: raise Fail('short5')
    if c[:5]==[0,0,1,1,0]:
        r,k1=ev(1,c[5:],k); return ev(n-1,[0,1,1,0,0]+r,k1)
    if L<7: raise Fail('short7b %s'%c)
    if c[:7]==[0,0,1,1,1,0,0]:
        r,k1=ev(1,c[7:],k); return ev(n-1,[0,1,1,0,1,1,0]+r,k1)
    raise Fail('halt %s'%c[:12])
F=[int(x) for x in '0011100'+'1100'*8+'0110'+'01'+'0110'*11+'0']
assert len(F)==90
c,k=F,0
for r in range(4):
    c,k=ev(1,c,k); c=[0]+c
    print(r,k,''.join(map(str,c)))
print(c==[0,0,1,1,0]+F, k==N1+1+N2)
