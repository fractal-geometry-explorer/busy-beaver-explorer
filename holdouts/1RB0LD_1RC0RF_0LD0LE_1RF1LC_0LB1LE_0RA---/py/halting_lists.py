"""Random small lists of the shape of the run of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- at a right-end visit
(prefix, blocks (010)^n, digits A=1010 B=0 C=0111010 D=0110, head F after the last block), run on the raw machine;
prints those that halt.  usage: python3 halting_lists.py SEED COUNT MAXBLOCK
"""
import random,sys
M="1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"
TR={}
for q in range(6):
    for b in range(2):
        p=M[q*7+b*3:q*7+b*3+3]
        TR[q,b]=None if p[0]=='-' else (int(p[0]),1 if p[1]=='R' else -1,ord(p[2])-65)
SEP={"A":"1010","B":"0","C":"0111010","D":"0110"}
def run(tape,maxsteps):
    t=[0]*40+[int(c) for c in tape]+[0]*40
    pos=40+len(tape);q=5;hi=pos;vis=0
    for n in range(maxsteps):
        x=TR[q,t[pos]]
        if x is None: return ("HALT",n,vis)
        t[pos]=x[0];pos+=x[1];q=x[2]
        if pos<5: t=[0]*40+t;pos+=40;hi+=40
        if pos>=len(t)-5: t+=[0]*40
        if pos>hi: hi=pos;vis+=1
    return ("run",n,vis)
random.seed(int(sys.argv[1]));N=int(sys.argv[2]);mx=int(sys.argv[3])
found={}
for it in range(N):
    k=random.randint(1,4)
    left=random.choice(["","0","1010","1","10","01010","11010","0011","001101010"])
    toks=[]
    s=left
    desc=[left]
    for i in range(k):
        n=random.randint(0,mx); d=random.choice("ABCD")
        s+="010"*n+SEP[d]; desc.append(f"{n}{d}")
    m=random.randint(1,mx+3); s+="010"*m; desc.append(str(m))
    r=run(s,30000)
    if r[0]=="HALT":
        key=" ".join(desc)
        if key not in found:
            found[key]=r
print(len(found),"halting of",N)
for k2,v in sorted(found.items(),key=lambda kv:kv[1][2])[:40]: print(k2,v)
