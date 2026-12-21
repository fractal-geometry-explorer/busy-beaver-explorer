# list map stepL as two nondeterministic transducers on run lists
import random, sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/py')
from listmap import stepL
def round_nft(R):
    tr=[]  # (s, a, out, t)
    for a in range(1,R+1):
        if a%2==0: tr.append(('S',a,(1,)*((a-2)//2)+(2,),'S'))
        else: tr.append(('S',a,(1,)*(a//2),'P'))
        tr.append(('P',a,(a+1,),'C')); tr.append(('C',a,(a,),'C'))
    return dict(init='S',pre=(2,),tr=tr,fin={'P':(1,),'C':()})
def ovf_nft():
    tr=[]
    for p in (0,1):
        X=('X',p)
        tr+= [(X,2,(2+p,),'Y'),(X,4,(1+p,1),('X',1)),(X,4,(1+p,2,1),'E'),(X,2,(1+p,1),'E')]
    tr+= [('Y',2,(2,),'Y'),('Y',4,(1,1),('X',1)),('Y',4,(1,2,1),'E'),('Y',2,(1,1),'E')]
    return dict(init=('X',1),pre=(1,1),tr=tr,fin={'E':()})
def run(nft,x):
    res=set()
    def go(s,i,out):
        if i==len(x):
            if s in nft['fin']: res.add(out+nft['fin'][s])
            return
        for (s0,a,o,t) in nft['tr']:
            if s0==s and a==x[i]: go(t,i+1,out+o)
    go(nft['init'],0,nft['pre']); return res
if __name__=='__main__':
    rng=random.Random(1); R=9; rn=round_nft(R); on=ovf_nft(); bad=0
    for t in range(20000):
        x=[rng.choice([1,2,2,2,3,4,4,5] if t%2 else [2,2,4]) for _ in range(rng.randint(1,10))]
        k,y=stepL(x)
        got=run(rn,x)|run(on,x)
        exp=set() if k=='X' else {tuple(y)}
        if got!=exp: bad+=1; print(x,k,y,got) if bad<5 else None
    print('bad',bad)
