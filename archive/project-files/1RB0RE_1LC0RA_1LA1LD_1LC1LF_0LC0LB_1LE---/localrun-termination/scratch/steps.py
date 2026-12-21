"""Token-step transitions of the local run of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---, with what part of the
right region each step reads."""
import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter, defaultdict
S='ABCDEF'
def parseR(cells):
    i=0; lead=0
    while i<len(cells) and cells[i]==1: lead+=1; i+=1
    bl=[]; starts=[]
    while i<len(cells):
        if cells[i]==0: bl.append(0); starts.append(i)
        else: bl[-1]+=1
        i+=1
    while bl and bl[-1]==0: bl.pop(); starts.pop()
    return lead,bl,starts
def run_events(tl,W=4):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*60
    s0=2*W+2; tstarts=[2*i for i in range(W)]+[2*W]; p=s0
    for b in tl: tstarts.append(p-1); p+=1+b
    pos=2*W; st=1; front=None; mx=pos; n=0; out=[]; stepmax=0
    while True:
        a=cells[pos]
        if st==5 and a==1: out.append(('HALT',stepmax)); return out
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1; mx=max(mx,pos); stepmax=max(stepmax,pos)
        if front is None and mx-pos>=4: front=pos+1
        if front is not None and pos<front:
            front=pos
            if pos+1 in tstarts:
                i=tstarts.index(pos+1)
                out.append(('EV',i,S[st],pos,list(cells[pos:]),stepmax)); stepmax=pos
        if pos<0: out.append(('EXIT',S[st],stepmax)); return out
def ttype(tl,i):
    if i<4: return 'w'
    if i==4: return 's'
    return tl[i-5]
def cls(x):
    if x is None: return '.'
    return str(x) if x<7 else 'n'
def lcls(x): return str(x) if x<9 else 'n'
if __name__=='__main__':
    rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    C=Counter(); EX={}
    for it in range(int(sys.argv[1])):
        L=rnd.randint(1,25)
        pre=[rnd.choice((1,2)) for _ in range(L)]
        stop=rnd.choice([[],[0],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]])
        rest=[rnd.choice((0,1,2,3,4,5,6,7,8)) for _ in range(rnd.randint(0,6))]
        tl=pre+stop+rest
        while tl and tl[-1]==0: tl.pop()
        ev=run_events(tl)
        for x,y in zip(ev,ev[1:]):
            if x[0]!='EV': continue
            _,i,q,pos,R,_=x
            lead,bl,starts=parseR(R)
            tt=ttype(tl,i-1) if i>0 else '-'
            # how far did the step read: y's stepmax relative to pos
            reach=y[-1]-pos
            # number of blocks of R touched: blocks whose start <= reach
            d=sum(1 for s in starts if s<=reach)
            pat=(tt,q,lcls(lead))+tuple(cls(b) for b in bl[:d])
            if y[0]=='EV':
                _,i2,q2,pos2,R2,_=y
                lead2,bl2,_=parseR(R2)
                # result prefix: blocks of R2 excluding the untouched suffix bl[d:]
                k=len(bl2)-len(bl[d:])
                same = bl2[k:]==bl[d:] if k>=0 else False
                res=(q2,lcls(lead2))+tuple(cls(b) for b in bl2[:k]) if same else ('?',)
            else:
                res=(y[0],)
            C[(pat,res)]+=1; EX.setdefault((pat,res),(tl,lead,bl[:d+1]))
    print(len(C))
    for k,v in sorted(C.items(),key=lambda kv:(str(kv[0][0][:2]),-kv[1])): print(v,k[0],'->',k[1])
