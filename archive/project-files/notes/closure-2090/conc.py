import sys, random
sys.path.insert(0,'/home/user/work')
from dbg import *
from msim import M
def inst(items, rnd):
    s=''
    for it in items:
        if it=='$': continue
        if it[0]=='s': s+=it[1]
        else:
            c=it[1]
            n=c if isinstance(c,int) else c[1]+3*rnd.randint(0,4)
            s+=it[0]*n
    return s
def run_conc(cfg, seed=0, maxsteps=10**6):
    rnd=random.Random(seed)
    L,q,R=cfg
    ls=inst(L,rnd); rs=inst(R,rnd)
    tape=dict(); pos=0; lo=-len(ls)
    for i,ch in enumerate(ls): tape[i-len(ls)]=int(ch)
    for i,ch in enumerate(rs): tape[i]=int(ch)
    st=q; steps=0
    def cells(k): return [tape.get(pos+i,0) for i in range(k)]
    first=True
    while steps<maxsteps:
        if not first:
            if st==4 and all(v==0 for p,v in tape.items() if p>=pos): break
            if st==4 and cells(3)==[1,0,1]: break
            if st==0 and cells(4)==[1,1,0,0]: break
        first=False
        sym=tape.get(pos,0); tr=M.table[st][sym]
        if tr is None: return 'HALT', steps
        w,d,s2=tr; tape[pos]=w; pos+=d; st=s2; steps+=1
        if pos<lo: return 'LEFT', steps
    mn=lo; mx=max(tape)
    t=''.join(str(tape.get(i,0)) for i in range(mn,mx+1))
    return (t[:pos-mn]+' '+'ABCDEF'[st]+'> '+t[pos-mn:]), steps, (ls+' | '+rs)
if __name__=='__main__':
    cfg=parse_cfg(sys.argv[1])
    for sd in range(3):
        r=run_conc(cfg,sd)
        print(r)

def rl(s):
    import re
    return re.sub(r'((?:10){3,}|(?:11){3,}|(?:00){3,})', lambda m: ' (%s)^%d '%(m.group(0)[:2],len(m.group(0))//2), s)
def multi(cfgs, seed, k):
    rnd=random.Random(seed)
    L,q,R=cfgs
    ls=inst(L,rnd); rs=inst(R,rnd)
    print(rl(ls),'|',rl(rs))
    tape={}; 
    for i,ch in enumerate(ls): tape[i-len(ls)]=int(ch)
    for i,ch in enumerate(rs): tape[i]=int(ch)
    pos=0; st=q; lo=-len(ls); n=0; steps=0
    while n<k:
        sym=tape.get(pos,0); tr=M.table[st][sym]
        if tr is None: print('HALT'); return
        w,d,s2=tr; tape[pos]=w; pos+=d; st=s2; steps+=1
        if pos<lo: print('LEFT'); return
        c=[tape.get(pos+i,0) for i in range(4)]
        if (st==4 and c[:3]==[1,0,1]) or (st==0 and c==[1,1,0,0]) or (st==4 and all(v==0 for p,v in tape.items() if p>=pos)):
            n+=1; mx=max(tape)
            t=''.join(str(tape.get(i,0)) for i in range(lo,mx+1))
            print(steps, rl(t[:pos-lo]),'ABCDEF'[st]+'>',rl(t[pos-lo:]))
