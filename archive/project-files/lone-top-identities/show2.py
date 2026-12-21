import sys; sys.path.insert(0,'.')
from rc import *
from fractions import Fraction as F
def tok(g):
    if g<10**5: return str(g)
    k=(g.bit_length()-1)//2
    best=None
    for kk in (k-1,k,k-2):
        for num in (1,2,3,4,6,8,12,16,24,32):
            for den in (1,3):
                base=F(num,den)*4**kk
                if base.denominator!=1 and (num*4**kk)%den: continue
                d=g-int(base)
                if best is None or abs(d)<abs(best[0]): best=(d,'%s%sQ%d'%(num,'/3' if den==3 else '',kk))
    d,name=best
    if abs(d)<10**7: return '%s%+d'%(name,d)
    import math
    return 'Q%d*%.4f'%(k,g/4**k)
if __name__=="__main__":
  Ws=rounds(int(sys.argv[1]))
  for k in map(int,sys.argv[2:]):
    W=Ws[k-1]
    s=[]
    for a,b in W:
        if a==0: s.append(tok(b))
        elif b==6: s.append('|')
        else: s.append('1^%d'%b)
    print('W_%d (%d tokens):'%(k,len(s)),' '.join(s))
