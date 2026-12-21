from ws import *
from val import Val
import pickle
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
for e in range(12,36):
    w,fl=epoch(w)
v=Val(w)-122873
pickle.dump((w,v),open('w36.pkl','wb'))
# binary digits
num,den=v.numerator,v.denominator
bits=[]
x=v
for k in range(1,3000):
    x*=2
    if x>=1: bits.append('1'); x-=1
    else: bits.append('0')
print(den.bit_length())
print(''.join(bits[:600]))
