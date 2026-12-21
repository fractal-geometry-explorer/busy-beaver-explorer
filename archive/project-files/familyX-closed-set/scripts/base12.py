import sys; sys.setrecursionlimit(100000)
import vx
x=vx.VX(vx.M1); x.start()
F='0011100'+'1100'*8+'0110'+'01'+'0110'*11+'0'
tok={'0110':'o','0010':'i','1100':'D'}
for r in range(4,48+4*int(sys.argv[1])): x.round()
s=x.word(); m=0
while s.startswith('00110'): s=s[5:]; m+=1
assert s.startswith(F); b=s[90:]
b+= '0'*((-len(b))%4)
w=''.join(tok[b[k:k+4]] for k in range(0,len(b),4))
print(x.round_no,'m',m,len(w)); print(w)
P='oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo'
print(w.startswith(P), w[-17:])
e=0;mx=-9;pf=w[:-17]
for c in pf: mx=max(mx,e); e+= -1 if c=='D' else 1
print('e(PF)',e,'max prefix',max(mx,e))
