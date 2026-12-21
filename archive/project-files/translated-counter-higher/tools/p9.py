# post-low9 state: lstack(rev REP)(base tp l0) {{A}}> 0^11 1^7 0^G 1^6 ...
import random,sys
from tm import table
T=table('1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA')
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(3,4)}
INV={v:k for k,v in SPT.items()}
def parse(tape,h,lo):
    # RecT: left of head: ...0 1 [C]; tokens from lo
    if not(tape.get(h-1,0)==1 and tape.get(h-2,0)==0): return None
    i=lo
    while tape.get(i,0)==1: i+=1
    i+=1
    toks=[]
    while i<h-2:
        if tape.get(i,0)!=0: return None
        i+=1; n=0
        while i<h-2 and tape.get(i,0)==1: n+=1;i+=1
        toks.append(n)
    return toks
def lab(toks):
    if len(toks)<2: return None
    if len(toks)%2==1:
        if toks[0]!=3: return None
        top='L'; rest=toks[1:]
    else:
        top=INV.get((toks[0],toks[1])); rest=toks[2:]
        if top is None: return None
    ds=[INV.get((rest[i],rest[i+1])) for i in range(0,len(rest),2)]
    if None in ds: return None
    return top+':'+''.join(ds)
def run(tp,REP,G=200,steps=200000):
    l0=[1]*3+[0]+[1]*60
    base=[0,0,1,1,1] if tp=='L' else [0,0]+[1]*SPT[tp][0]+[0]+[1]*SPT[tp][1]
    left=l0+base
    for d in REP: left+=[0]+[1]*SPT[d][0]+[0]+[1]*SPT[d][1]
    right=[0]*11+[1]*7+[0]*G+[1]*6+[0]*200
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    lo=-len(left)+4
    h=0;q=0
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2:
            t=parse(tape,h,lo)
            if t is not None:
                lb=lab(t)
                if lb and tape.get(h,0)==0 and tape.get(h+1,0)==0 and len(lb)>=len(REP)+2: return st,h,lb,''.join(str(tape.get(i,0)) for i in range(h,h+12))
        if h< -len(left)+5: return ('LEFTWALL',st)
    return None
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 20):
        tp=random.choice('L12'); n=random.randint(1,6)
        REP=''.join(random.choice('m012') for _ in range(n))
        print(tp+':'+REP, run(tp,REP))
