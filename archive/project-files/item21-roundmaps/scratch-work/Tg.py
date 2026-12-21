# general round map (conjectured) for 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA
def Tg(s):
    if s[0]=='A':
        a=s[1]
        if a%2: return ('A',(3*a+5)//2)
        return ('S',a//2-1,(a//2,))
    _,a,cs=s
    if a==1: return ('halt',)
    if a%2==1:
        return ('S',(a-3)//2,((a-1)//2,cs[0]+2)+cs[1:])
    k=len(cs); O=a; E=0; j=0
    while True:
        # O includes a,c1,..,c_{2j-1}; E = c2..c_{2j}; next odd-position block is c_{2j+1} = cs[2j]
        if 2*j>=k:   # all consumed, k = 2j
            return ('A',3+3*O//2+E)
        O+=cs[2*j]
        if cs[2*j]%2==1:   # stop at c_{2j+1}
            if 2*j+1==k: return ('A',(3*O+7)//2+E)
            return ('S',(O+3)//2+E+2*j,((O-1)//2+cs[2*j+1]-j,)+cs[2*j+2:])
        if 2*j+1==k:
            return ('S',O//2+E+k+1,(O//2-(k+1)//2,))
        E+=cs[2*j+1]; j+=1
