# check the level-2 jump on exact data: pretend the binding timer and F are Res atoms holding exact residues, jump,
# and compare with the exact jump (small K so that the exact computation is possible)
import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pskip as P, math, random
from res import Res, _mk
M=P.RESMOD
for t in range(30):
    F=random.randrange(2**5000,2**5001); a=9; b=random.randrange(10**12); x=random.randrange(10**4,10**5)*1920+random.randrange(1920); bd=1920
    K=(x-4*bd-64)//bd
    exact=pow(a,K)*F+b*(pow(a,K)-1)//(a-1)
    A=P.Atom(x%M, M, x.bit_length()-1)
    Kat_r=((A.r-(4*bd+64))-((A.r-(4*bd+64))%bd))//bd
    Kres=_mk({P.Atom(Kat_r, M//bd, 3000):1},0)
    Fr=Res.of(F,M)
    xg,Mr=P.pow_res(a,Kres,M*(a-1)); geo=(xg-1)//(a-1); aK2,Mr2=P.pow_res(a,Kres,M); Mf=math.gcd(Mr//(a-1),Mr2)
    val=(aK2*Fr.r+b*geo)%Mf
    assert val==exact%Mf, t
print('level-2 jump residues agree; final modulus bits', Mf.bit_length())
