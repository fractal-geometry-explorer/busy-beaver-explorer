# README's stack map for 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA
def T(s):
    if s[0]=='A':
        a=s[1]
        if a%2: return ('A',(3*a+5)//2)
        return ('S',a//2-1,(a//2,))
    _,a,cs=s
    if a==1: return ('halt',)
    c1=cs[0]
    if a%2==1:
        assert c1%2==0, s
        return ('S',(a-3)//2,((a-1)//2,c1+2)+cs[1:])
    if c1%2==1:
        if len(cs)==1: return ('A',(3*a+3*c1+7)//2)
        return ('S',(a+c1+3)//2,((a+c1-1)//2+cs[1],)+cs[2:])
    k=len(cs)
    O=a+sum(cs[0::2]); E=sum(cs[1::2])
    if k%2==0: return ('A',3*O//2+E+3)
    return ('S',O//2+E+k+1,(O//2-(k+1)//2,))
