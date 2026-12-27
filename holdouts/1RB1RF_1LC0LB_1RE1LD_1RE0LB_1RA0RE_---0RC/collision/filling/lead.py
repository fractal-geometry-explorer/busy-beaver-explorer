# top D base-3 digits of 2^w relative to 3^Z: returns t=floor(2^w*32/81 *3^D/3^Z) (interval checked)
from fractions import Fraction as F
Z=40722649898
def powlead(w,P=400):
    # lo*3^e<=2^w<=hi*3^e
    lo=hi=1;e=0
    for b in bin(w)[2:]:
        lo*=lo;hi*=hi;e*=2
        if b=='1': lo*=2;hi*=2
        while lo>=3**P: lo//=3;hi=hi//3+1;e+=1
    return lo,hi,e
def T3(u):return u//3+(4 if u%3==2 else 0)
if __name__=="__main__":
  for f in range(64543872998,64543873025): # flip width
    w=f-1
    lo,hi,e=powlead(w)
    D=60
    # aE ~ 2^w*32/81
    sh=Z-e-D
    a=lo*32//81//3**sh; b=(hi*32//81+1)//3**sh
    assert a==b,(a,b)
    top=a; car=top//3**D; u=top%3**D
    n=D
    while n and u<3**(n-1): n-=1
    outs=set()
    for c in range(7):
        x=u+c;r=D;tr=[]
        while x not in(0,5) and r>0:
            if x%3==2 and x//3+4>=3**(r-1): tr=('OVF',x,r);break
            x=T3(x);r-=1
        if tr==[]: tr=(x,r)
        outs.add(tr)
    print(f,"carries",car,"K",D-n,"val",round(u/3**D,4),"outcomes(value,digits left)",outs)
