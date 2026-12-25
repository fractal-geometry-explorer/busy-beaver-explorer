import sys, ex, lead, pr2
from fractions import Fraction as Fr
Zs=int(sys.argv[1]); ex.Z=Zs; lead.Z=Zs
import math
wf=int(Zs*math.log2(3)-math.log2(32/81))  # width where aE ~ 3^Z
def ld(w):
    v=(32*2**w)//81
    return v//3**(Zs-60) if Zs>60 else v*3**(60-Zs)
ex.lead=ld; pr2.lead=ld
P={tuple(ex.b12(ex.pk[i])):Fr(1,9) for i in range(9)}
for w in range(wf-8,wf+4):
    t=ld(w-1); print('flip',w,'carries',t//3**60,'top', (t%3**60)//3**48)
    P=pr2.run(P,w)
