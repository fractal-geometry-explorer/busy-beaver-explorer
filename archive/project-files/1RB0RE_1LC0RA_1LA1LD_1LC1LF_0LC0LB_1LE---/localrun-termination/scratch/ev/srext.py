import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def last1(c):
    i=len(c)-1
    while i>=0 and c[i]==0: i-=1
    return i
def run(tl, W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*80
    e0=last1(cells)
    pos=2*W; st=1; stack=[]; sweep_next=None; C=Counter()
    while True:
        a=cells[pos]
        for s in stack: s[3]=max(s[3],pos)
        if st==5 and a==1:
            for s in stack: C[('halt-in-SR reach-e',s[3]-s[2])]+=1
            return C
        if st==0 and a==0 and cells[pos+1]==1 and (cells[pos+2]==0 or (cells[pos+2]==1 and cells[pos+3]==0)):
            if pos!=sweep_next:
                e=last1(cells); stack.append([pos,len(stack),e,pos])
                C[('SR start: e-e0',e-e0)]+=1
            sweep_next = pos+2 if cells[pos+2]==0 else pos+3
        tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        while stack and pos<stack[-1][0]:
            p,d,e,mx=stack.pop()
            C[('SR exit',S[st],'reach-e',mx-e,'newlast-e',last1(cells)-e)]+=1
        if pos<0: return C
tot=Counter(); rnd=random.Random(3)
for it in range(int(sys.argv[1])):
    L=rnd.randint(1,16)
    tl=[rnd.choice((1,2,1,2,1,2,0,3,4,5,6,7)) for _ in range(L)]
    while tl and tl[-1]==0: tl.pop()
    tot+=run(tl)
for k,v in sorted(tot.items(),key=str): print(v,k)
