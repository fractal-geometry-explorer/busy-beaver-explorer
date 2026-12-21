import sys, random; sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from group_macro import *
T={}
for i,tr in enumerate(M.split('_')):
    for r in (0,1):
        s=tr[3*r:3*r+3]
        T[(i,r)]=None if s=='---' else (int(s[0]), 1 if s[1]=='R' else -1, ord(s[2])-65)
def real_frames(cells, steps, maxf):
    PAD=100000
    tape=bytearray(PAD)+bytearray(cells)+bytearray(PAD*4)
    pos=PAD+len(cells); vmax=pos-1; st=1; out=[]
    for n in range(steps):
        if st==1 and pos>vmax:
            # B at a new right cell: record groups of cells PAD-ish..pos
            s=bytes(tape[:pos]).lstrip(b'\0')
            out.append(''.join('1' if c else '0' for c in s))
            if len(out)>=maxf: return out,None
        vmax=max(vmax,pos)
        sym=tape[pos]; t=T[(st,sym)]
        if t is None: return out,('HALT',n)
        tape[pos]=t[0]; pos+=t[1]; st=t[2]
    return out,None
seed=int(sys.argv[1]); N=int(sys.argv[2]); STEPS=int(float(sys.argv[3]))
rnd=random.Random(seed); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
tot=agree=0
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,5)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    e=rnd.choice([1,3])
    cells=[int(c) for c in ''.join('01'*p+'11'*q for p,q in reversed(gs))+'01'*e]
    rf,h=real_frames(cells,STEPS,400)
    if h: print('REAL HALT',gs,e,h)
    rl=[]
    for s in rf[1:]:
        fr=frame_from_tmrun_line(s); rl.append((fr[0],tuple(fr[1])))
    G,Y=cs_from_bright(e,gs)
    _,_,hist=run_macro(G,Y,3*len(rl)+50)
    mac=[]
    for g,y in hist:
        if y=='_': mac.append((1,tuple(g)))
        elif y.endswith('_') and y[:-1]=='01'*(len(y[:-1])//2): mac.append((len(y[:-1])//2+1,tuple(g)))
    j=0; ok=0
    for fr in rl:
        while j<len(mac) and mac[j]!=fr: j+=1
        if j>=len(mac): break
        ok+=1; j+=1
    tot+=len(rl); agree+=ok
    if ok<len(rl): print('MISMATCH tape',t,fmt(list(reversed(gs))),e,'agree',ok,'of',len(rl))
print('tapes',N,'real frames',tot,'found in order in macro',agree)
