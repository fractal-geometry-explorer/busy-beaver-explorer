import sys,random,itertools
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
seed=int(sys.argv[1]); trials=int(sys.argv[2]); mode=sys.argv[3]
rnd=random.Random(seed); H=0; E=0; res=[]
for tr in range(trials):
    L=rnd.randint(10,80)
    if mode=="bits": w=bytes(rnd.randint(0,1) for _ in range(L))
    else: # runs of 1s separated by 0^3, plus one perturbed zero run
        rs=[]
        for _ in range(rnd.randint(2,6)): rs += [(1,rnd.randint(1,30)),(0,3)]
        i=rnd.randrange(len(rs)//2-1)*2+1; rs[i]=(0,int(mode[4:]) if len(mode)>4 else rnd.choice([1,5,9,2,4,6]))
        w=b"".join(bytes([k])*l for k,l in rs)
    w=b"\x01"+w+(b"\x00\x00\x00" if mode=="bits" else b"")
    K=rnd.choice([94,198,418,838])+rnd.randint(0,3)*0
    out="ok"
    try:
        for n,t,K2,Z,ww,c in P.phases((0,0,K,1,w)):
            if n>=6: break
    except P.Halt as h: out="HALT"; H+=1
    except Exception as e: out="ERR"; E+=1
    res.append(out)
    if out=="HALT" and H<=5: print("HALT on", " ".join(f"{k}^{len(list(g))}" for k,g in itertools.groupby(w)), "K",K)
print(mode,"trials",trials,"halts",H,"engine errors",E)
