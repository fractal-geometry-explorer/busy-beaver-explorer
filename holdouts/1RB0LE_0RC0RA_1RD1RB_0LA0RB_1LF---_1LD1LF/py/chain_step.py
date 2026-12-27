"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the chain of units with the letters in transit, as in lean/Chain.lean.

A state is (l, cs, e): the left-end item (mark, size), the units left to right as (size, letters still to send to
the left neighbour), and the letters waiting at the right end.  enc writes it as a list of units of the sweep rule
(unit_rule.py), cstep is one step of the chain.  Same definitions as Chain.lean (cenc, cstep), one for one.

    python3 chain_step.py run N          N steps on the run, each compared with one sweep of the rule
    python3 chain_step.py random N SEED  N random states: wherever cstep has a case, one sweep of enc agrees
"""
import sys, random
G=dict(P3=1,P6=3,Q=3,R=2,F=0,S=0,T=0,E=0); MK=dict(P3='S',F='S')
def mk(z): return MK.get(z,'I')
def turn(us):
    if len(us)>=2 and us[0]%3==0 and 3<=us[0]: return 'P6'
    return 'P3'
def nxt(z,u,us):
    r=u%3
    t={('P3',2):lambda: turn(us), ('P6',0):lambda: 'Q' if u>=3 else None, ('Q',2):lambda:'R', ('R',2):lambda:'R',
       ('Q',0):lambda: turn(us) if u>=3 else None, ('R',0):lambda: turn(us) if u>=3 else None,
       ('F',0):lambda:'R' if u>=3 else None, ('S',0):lambda:'R' if u>=3 else None,
       ('S',1):lambda: turn(us) if u>=4 else None, ('T',1):lambda: turn(us) if u>=4 else None, ('E',2):lambda:'F'}
    f=t.get((z,r)); return f() if f else None
def atLeft(z,u):
    if u<3: return None
    return {('P3',1):2,('P3',2):0,('P3',0):1,('Q',1):1,('Q',2):2,('Q',0):0,('R',1):1,('R',2):2,('R',0):0,
            ('S',2):1,('S',0):2,('S',1):0,('T',2):1,('T',0):2,('T',1):0}.get((z,u%3))
# letters: 'P','R',('T',w)
def off(p): return 2 if p in (['R'],['P']) else 0
def pre(p):
    if len(p)==2 and p[0]=='R' and isinstance(p[1],tuple): return [('S',0),('I',p[1][1]+2)]
    if len(p)==1 and isinstance(p[0],tuple): return [('I',p[0][1])]
    return []
def isT(p): return len(p)==1 and isinstance(p[0],tuple)
def citem(a,c,np):
    u,p=c
    if isT(np): return ('T',max(u+a-1,0))
    if p==['R']: return ('S',u+a)
    if p==['P']: return ('S',u+a+1)
    return ('I',u+a)
def npof(r,e): return e if not r else r[0][1]
def encs(a,cs,e):
    out=[]
    for i,c in enumerate(cs):
        out+=pre(c[1]); out.append(citem(a,c,npof(cs[i+1:],e))); a=off(c[1])
    return out+pre(e)+[('E',14+a)]
def enc(s):
    l,cs,e=s
    return [l]+encs(2 if l[0]=='S' else 0,cs,e)
def sub(a,b): return max(a-b,0)
def wave(z,us,acc,e):
    while True:
        if not us: return None
        if len(us)==1:
            u=us[0]; k=atLeft(z,u)
            if k is None: return None
            if k==0: return (('I',5),[(sub(u,3)+G[z],['R'] if z=='P3' else [])]+acc,e)
            return ((mk(z),u+k+G[z]),acc,e)
        u,v,rest=us[0],us[1],us[2:]
        z2=nxt(z,u,us[1:])
        if z2 is None: return None
        if not G[z2]<=u+G[z]: return None
        if z=='P3' and u==2:
            if z2!='P6': return None
            if len(acc)==1:
                w=acc[0]
                if not(w[1]==[] and e==[]): return None
                acc=[]; e=['R',('T',w[0])]
            elif len(acc)>=2:
                w,y=acc[0],acc[1]
                if not(w[1]==[] and y[1]==[]): return None
                acc=[(y[0],['R',('T',w[0])])]+acc[2:]
            else: return None
        else:
            s=u+G[z]-G[z2]
            if z2=='P3' and s<2: return None
            acc=[(s-(2 if z2=='P3' else 0), ['R'] if z=='P3' else [])]+acc
        z=z2; us=us[1:]
def firstPlain(r,e):
    if r: return pre(r[0][1])==[] and not isT(npof(r[1:],e))
    return pre(e)==[]
def sstop(us,s,r,e):
    z2=nxt('S',s,us)
    if z2 is None or not G[z2]<=s+2: return None
    c=s+2-G[z2]
    if z2=='P3' and c<2: return None
    return wave(z2,us,[(c-(2 if z2=='P3' else 0),[])]+r,e)
def tstop(us,c,w,r,e):
    # r: y::r' with y.p=[T w], or [] with e=[T w]
    if c<2: return None
    if r: acc_tail=[(r[0][0],[])]+r[1:]; e2=e
    else: acc_tail=[]; e2=[]
    u=c-1
    if u==1:
        z2=turn(us); m=w
    else:
        z2=nxt('T',u,us)
        if z2 is None or not G[z2]<=u+w+2: return None
        m=u+w+2-G[z2]
    if z2=='P3' and m<2 and u!=1: return None
    cu = w if u==1 else m-(2 if z2=='P3' else 0)
    return wave(z2,us,[(cu,[])]+acc_tail,e2)
def s0stop(us,w,c,r,e,isE):
    if len(us)<2: return None
    v,rest=us[0],us[1:]
    z2=nxt('R',v,rest)
    if z2 is None or not G[z2]<=v+1: return None
    s=v+2-G[z2]
    if z2=='P3' and s<2: return None
    vv=s-(2 if z2=='P3' else 0)
    if isE: return wave(z2,rest,[(vv,[])],[('T',w)])
    return wave(z2,rest,[(vv,[]),(c,[('T',w)])]+r,e)
def estop(us):
    if len(us)<2: return None
    x=us[0]
    if not(x%3==0 and x>=3): return None
    return wave('R',us[1:],[(x-3,['P'])],[])
def cgo(us,cs,e):
    while cs:
        c,r=cs[0],cs[1:]
        np=npof(r,e)
        if isT(np):
            if c[1]!=[]: return None
            return tstop(us,c[0],np[0][1],r,e)
        p=c[1]
        if p==[]: us=[c[0]]+us; cs=r; continue
        if p==['R']:
            if c[0]==0 or not firstPlain(r,e): return None
            return sstop(us,c[0],r,e)
        if p==['P']:
            if not(r==[] and e==[]): return None
            return sstop(us,c[0]+1,r,e)
        if len(p)==2 and p[0]=='R' and isinstance(p[1],tuple):
            return s0stop(us,p[1][1],c[0],r,e,False)
        return None
    if e==[]: return estop(us)
    if len(e)==2 and e[0]=='R' and isinstance(e[1],tuple): return s0stop(us,e[1][1],None,[],e,True)
    return None
def leftS(l,cs,e):
    k=atLeft('S',l)
    if k is None: return None
    if k==0: return (('I',5),[(sub(l,3)+2,[])]+cs,e)
    return (('I',l+k+2),cs,e)
def cstep(s):
    l,cs,e=s
    if l[0]=='S':
        if l[1]==0 or not cs or not firstPlain(cs,e): return None
        return leftS(l[1],cs,e)
    if l[0]=='I': return cgo([l[1]],cs,e)
    return None
def rand(n,seed):
    import unit_rule as U
    random.seed(seed); ok=none=0
    P=[[],[],[],['R'],['R',('T',0)],[('T',0)]]
    for _ in range(n):
        cs=[]
        for i in range(random.randint(1,6)):
            p=list(random.choice(P))
            if p and isinstance(p[-1],tuple): p[-1]=('T',random.randint(0,12))
            cs.append((random.randint(0,12),p))
        if random.random()<0.3: cs[-1]=(cs[-1][0],['P'])
        e=random.choice([[],[],['R',('T',random.randint(0,12))],[('T',random.randint(0,12))]])
        s=((random.choice('IS'),random.randint(0,15)),cs,e)
        s2=cstep(s)
        if s2 is None: none+=1; continue
        assert list(U.sweep(enc(s)) or [])==enc(s2), s
        ok+=1
    print(f'{ok} random states with a case agree with the rule ({none} without a case)')
def run(N):
    import unit_rule as U
    its=[('I',5),('S',12),('S',2),('I',14),('I',12),('I',9),('I',9),('S',15),('I',8),('I',12),('I',2),('I',3),('I',2),('S',28),('E',16)]
    for _ in range(18): its=U.sweep(its)
    s=(its[0],[(u,[]) for _,u in its[1:-1]],[])
    for k in range(N):
        assert enc(s)==its
        s=cstep(s); its=U.sweep(its)
        assert s is not None and enc(s)==its, k
    print(f'chain and rule agree on all {N} sweeps from step 18,219 + 18 sweeps')
if __name__=='__main__':
    if sys.argv[1]=='run': run(int(sys.argv[2]))
    else: rand(int(sys.argv[2]),int(sys.argv[3]))
