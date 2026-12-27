"""Random small lists of the shape of the run of 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- at a right-end visit
(blocks (01)^n with separators 0 or 1, a final 1 under the head in state A), run on the raw machine; prints those that
halt.  usage: python3 halting_lists.py SEED COUNT MAXBLOCK MINBLOCK
"""
import random,sys
M="1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---"
TR={}
for q in range(6):
    for b in range(2):
        p=M[q*7+b*3:q*7+b*3+3]
        TR[q,b]=None if p[0]=='-' else (int(p[0]),1 if p[1]=='R' else -1,ord(p[2])-65)
def run(tape,maxsteps):
    t=[0]*40+[int(c) for c in tape]+[0]*40
    pos=40+len(tape)-1;q=0;hi=pos;vis=0
    for n in range(maxsteps):
        x=TR[q,t[pos]]
        if x is None: return ("HALT",n,vis)
        t[pos]=x[0];pos+=x[1];q=x[2]
        if pos<5: t=[0]*40+t;pos+=40;hi+=40
        if pos>=len(t)-5: t+=[0]*40
        if pos>hi: hi=pos;vis+=1
    return ("run",n,vis)
random.seed(int(sys.argv[1]));N=int(sys.argv[2]);mx=int(sys.argv[3]);mn=int(sys.argv[4])
found={};tot=0
for it in range(N):
    k=random.randint(1,4)
    left=random.choice(["1","","1011"])
    s=left;desc=[left]
    for i in range(k):
        n=random.randint(mn,mx); d=random.choice("01")
        s+="01"*n+d; desc.append(f"{n}/{d}")
    m=random.randint(mn,mx+3); s+="01"*m+"1"; desc.append(str(m))
    r=run(s,40000)
    if r[0]=="HALT": found.setdefault(" ".join(desc),r)
print(len(found),"halting of",N)
for k2,v in sorted(found.items(),key=lambda kv:kv[1][2])[:25]: print(k2,v)  # n/s: a block (01)^n and the separator after it
