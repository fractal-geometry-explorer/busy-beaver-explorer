# Route B of a 000 (M1 orientation: slow side left): a head moving left reaches the pair 0011 in the phase that turns
# back, leaving 000 behind it; what does the next head that reaches the 000 do?  Random sparse defects (duplicated
# cells) are placed right of the pair; the head comes from far right, so it crosses them first, as in the run.
# usage: python3 tools/defectgas/routes.py MACHINE [ARRIVAL_STATE_INDEX]   (3 = D for 1RB---_1RC1RB..., 2 = C for 1RB1RA_1LC0RA...)
import sys,random
from collections import Counter
from tm import parse
M=sys.argv[1]; T=parse(M)

# M1: leftward cycle C0 D1 D0 E1
def build(rightwalls,R=160):
    # tape dict: background left of 0, word 0011 at cells 0..3, then right part: alternating with duplicated cells at given offsets
    t={}
    for i in range(-300,0): t[i]=(i+1)%2  # cell -1 =0? ensure cell -1 != word[0]=0 -> cell -1 must be 1
    t[-1]=1
    for i in range(-2,-300,-1): t[i]=1-t[i+1]
    w='0011'
    for i,c in enumerate(w): t[i]=int(c)
    v=1-int(w[-1]); x=len(w)
    for i in range(R):
        t[x]=v; x+=1
        if i in rightwalls: t[x]=v; x+=1   # duplicate -> wall
        v^=1
    for i in range(x,x+300): t[i]=v; v^=1
    return t
ARR=int(sys.argv[2]) if len(sys.argv)>2 else 3   # arrival state index required at cell 4 (D=3)
def trial(rw,start=200,far=170):
    t=build(rw,R=400)
    res=None
    for s in range(6):
        for j in range(4):
            tt=dict(t); p=start+j; st=s; n=0; ok=True
            r=tt[p]
            if T[(st,r)] is None or T[(st,r)][1]!=-1: continue
            # run until head reaches cell 4 moving left, or turns back
            while n<5000:
                r=tt[p];tr=T[(st,r)]
                if tr is None: ok=False;break
                w,d,ns=tr;tt[p]=w;p+=d;st=ns;n+=1
                if p==4 and d==-1: break
                if p>start+20: ok=False;break
            if not ok or p!=4 or st!=ARR: continue
            formed=False
            for n in range(40000):
                r=tt.get(p,0);tr=T[(st,r)]
                if tr is None: return 'HALT'
                w,d,ns=tr;tt[p]=w;p+=d;st=ns
                if not formed and tt[-1]==1 and tt[0]==0 and tt[1]==0 and tt[2]==0 and tt[3]==1 and abs(p-1)>8: formed=True
                if formed:
                    if not (tt[-1]==1 and tt[0]==0 and tt[1]==0 and tt[2]==0 and tt[3]==1): return 'destroyed'
                    if d==-1 and p==3: return 'arrive '+'ABCDEF'[st]
                if p>far: return 'far' if formed else 'noform'
                if p<-30: return 'leftexit'
            return 'timeout'
    return None
if __name__=='__main__':
    print('single wall at offset g (duplicated cell index):')
    for g in range(1,40):
        print(g, trial({g}), end=' | ')
    print()
    random.seed(2); C=Counter(); ex={}
    for _ in range(1500):
        rw=set(random.sample(range(1,80),random.randint(1,6)))
        o=trial(rw)
        if o is None: continue
        C[o]+=1; ex.setdefault(o,sorted(rw))
    print(C); print(ex)
