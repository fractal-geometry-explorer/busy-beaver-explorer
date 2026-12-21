from driver import *
import sys
N=int(sys.argv[1])
# fast raw sim of qi on flat array
SZ=400000; tape=bytearray(SZ); h=SZ//2; st=0
TR={k:v for k,v in QI.items()}
def cfg_of_flat():
    # 'R' form: r = tape[h:], l = tape[h-1::-1]
    return None
def norm_flat():
    i=0;j=SZ-1
    l=tape[:h][::-1]; r=tape[h:]
    return (tuple(l).__class__(bytes(l).rstrip(b'\x00')), None)
def flatnorm(c):
    a,b,q=norm(c)
    return (bytes(a),bytes(b),q)
c=CFGS[0]; t=0
for j in range(N):
    res,cm,c2=drive(c,maxcmds=1)
    g=flatnorm(c2); n=0
    while True:
        l=bytes(tape[h-1::-1]).rstrip(b'\x00') if h>0 else b''
        r=bytes(tape[h:]).rstrip(b'\x00')
        if (l,r,st)==g: break
        b=tape[h]; q2,w,d=TR[(st,b)]; tape[h]=w; h+=1 if d=='R' else -1; st=q2; n+=1; t+=1
        if n>3*10**6: print("MISMATCH",j,cm); sys.exit()
    c=c2
print("ok",N,"steps",t)
