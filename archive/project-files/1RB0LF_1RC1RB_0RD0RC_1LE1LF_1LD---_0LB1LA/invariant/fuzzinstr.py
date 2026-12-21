import sys,random,itertools,ctypes
sys.path.insert(0,'/tmp/inv/pm/py')
import phasemap as P
lib=P._lib; buf=(ctypes.c_long*16)()
rnd=random.Random(int(sys.argv[1])); trials=int(sys.argv[2])
import collections; tot_safe=[0]*16; halts=0
for tr in range(trials):
    rs=[]
    for _ in range(rnd.randint(2,6)): rs += [(1,rnd.randint(1,30)),(0,3)]
    w=b"\x01"+b"".join(bytes([k])*l for k,l in rs)
    K=rnd.choice([94,198,418,838]); lib.clrcnt()
    try:
        for n,t,K2,Z,ww,c in P.phases((0,0,K,1,w)):
            if n>=6: break
        lib.getcnt(buf)
        for i in range(16): tot_safe[i]+=buf[i]
    except P.Halt as h:
        halts+=1; lib.getcnt(buf); print("halt run classes:", {f"m%4={i//4} next={(i//2)%2}{i%2}":buf[i] for i in range(16) if buf[i] and (i//4)>=2 or (buf[i] and i//4==1 and (i//2)%2==0)})
    except Exception: pass
print("halts",halts); print("non-halting runs:",{f"m%4={i//4} next={(i//2)%2}{i%2}":tot_safe[i] for i in range(16) if tot_safe[i]})
