"""Check the binary decrement of 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD for every position j of the lowest
set bit: A> 0 a^x (b_i a^y_i)... with b_1..b_{j-1}=0, b_j=1, x>=1, y_1..y_j>=1 goes in 6(x+y_1+..+y_{j-1})+10 steps
to A> 0 a^(x+2) with b_1..b_{j-1}=1, b_j=0, y_j-1, rest unchanged (tape shifted 2 cells left)."""
import random, sys
M='1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD'
def parse(m):
    t=[]
    for g in m.split('_'):
        row=[]
        for y in (0,1):
            s=g[3*y:3*y+3]
            row.append(None if s[2]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65))
        t.append(row)
    return t
T=parse(M)
def enc(x,bits,ys):
    c=[0]+[1,0]*x
    for b,y in zip(bits,ys): c+=[b]+[1,0]*y
    return c
def run_event(cells, maxn=10**7):
    """head on cells[0] in A, left blank; run to the next event (A, left blank, reading 0)"""
    off=10; tape=[0]*off+cells+[0]*20; p=off; q=0; n=0
    while True:
        if p<1: tape=[0]*100+tape; p+=100
        if p>=len(tape)-2: tape+=[0]*100
        tr=T[q][tape[p]]
        if tr is None: return None
        tape[p],d,q=tr; p+=d; n+=1
        if q==0 and tape[p]==0 and not any(tape[:p]): return n, tape[p:]
        if n>maxn: return 'long'
def strip(c):
    while c and c[-1]==0: c=c[:-1]
    return c
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 10
random.seed(5); bad=0; cnt=0
for trial in range(3000):
    k=random.randint(1,KMAX); j=random.randint(1,k)
    bits=[0]*(j-1)+[1]+[random.randint(0,1) for _ in range(k-j)]
    ys=[random.randint(1,9) for _ in range(j)]+[random.randint(0,9) for _ in range(k-j)]
    if bits[-1]==0 and ys[-1]==0: ys[-1]=1
    x=random.randint(1,12)
    r=run_event(enc(x,bits,ys))
    nb=[1]*(j-1)+[0]+bits[j:]; ny=list(ys); ny[j-1]-=1
    exp_n=6*(x+sum(ys[:j-1]))+10
    ok = r not in (None,'long') and r[0]==exp_n and strip(r[1])==strip(enc(x+2,nb,ny))
    cnt+=1; bad+= not ok
    if not ok and bad<5: print('BAD',x,bits,ys,r if r in (None,'long') else r[0], exp_n)
print(cnt,'decrements checked,',bad,'failures')
