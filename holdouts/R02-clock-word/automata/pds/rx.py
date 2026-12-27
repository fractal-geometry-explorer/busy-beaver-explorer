# does the right tape beyond a K-cell window stay L1-valid during real trips?
import sys,random,collections
from sim import T,word,rl
random.seed(2)
def l1step(x,b):
    if x=='X': return 'X'
    if x=='B': return 'B' if b==0 else ('L',1)
    if x[0]=='L':
        if b==1: return ('L',(x[1]+1)%4)
        return 'S' if x[1]==2 else 'X'
    if x=='S': return ('R',1) if b==1 else 'X'
    if b==1: return ('R',(x[1]+1)%4)
    return 'S' if x[1] in (1,2) else 'X'
K=int(sys.argv[2]); bad=collections.Counter(); res=collections.Counter(); shown=0
for t in range(int(sys.argv[1])):
    nb=random.randint(1,10); rs=[]
    for i in range(nb):
        last=i==nb-1; c=last or random.random()<0.2; m=random.choice([0,0,0,1,1,2,3,5])
        rs.append(4*m+(2 if c else 1))
    W=word(rs);G=8
    tp=[0]*G+[0]*6+[0]+W+[0]*3000
    pos=G+6;st=5;n=0;hi=G+8+len(W)
    while n<200000:
        # class of tape beyond window
        q='B'
        for i in range(hi+2,pos+K-1,-1): q=l1step(q,tp[i])
        if q=='X':
            bad['ABCDEF'[st]]+=1
            if shown<12: shown+=1; print(rl(tp,pos,st,G,hi))
            break
        tr=T[(st,tp[pos])]
        if tr is None: res['halt']+=1;break
        w,d,s=tr;tp[pos]=w;pos+=d;st=s;n+=1;hi=max(hi,pos+2)
        if pos<G: res['exit']+=1;break
        if pos==G and st==4 and tp[G]==1: res['ret']+=1;break
    else: res['cap']+=1
print(K,res,bad)
