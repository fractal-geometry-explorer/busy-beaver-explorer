"""Find nested sweep-runs in local runs: a run starts when the head, in state A on a 0, starts sweeping
(A> 0 1 0 or A> 0 1 1 0) not as the continuation of a sweep; it ends when the head moves left of its start."""
import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def run(tl, W=4, verbose=False):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*80
    pos=2*W; st=1; n=0
    stack=[]   # [start, entry info]
    sweep_next=None   # position where a sweep would continue
    recs=[]
    while True:
        a=cells[pos]
        if st==5 and a==1:
            return 'halt',recs,stack
        # sweep detection
        if st==0 and a==0 and cells[pos+1]==1 and (cells[pos+2]==0 or (cells[pos+2]==1 and cells[pos+3]==0)):
            if pos!=sweep_next:
                stack.append([pos,n,len(stack)])
            sweep_next = pos+2 if cells[pos+2]==0 else pos+3
        tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
        while stack and pos<stack[-1][0]:
            p,n0,d=stack.pop()
            recs.append((d,p,n0,n,S[st],tuple(cells[pos:pos+3])))
        if pos<0: return 'exit'+S[st],recs,stack
if __name__=='__main__':
    rnd=random.Random(int(sys.argv[2])); C=Counter(); ex={}
    for it in range(int(sys.argv[1])):
        L=rnd.randint(1,14)
        tl=[rnd.choice((1,2,1,2,1,2,0,3,4,5,6,7)) for _ in range(L)]
        while tl and tl[-1]==0: tl.pop()
        o,recs,stk=run(tl)
        md=max([r[0] for r in recs]+[-1])
        for r in recs:
            k=(r[0],r[4],r[5])
            C[k]+=1; ex.setdefault(k,tl)
        C[('outcome',o,'maxdepth',md)]+=1
    for k,v in sorted(C.items(),key=str): print(v,k,ex.get(k,''))
