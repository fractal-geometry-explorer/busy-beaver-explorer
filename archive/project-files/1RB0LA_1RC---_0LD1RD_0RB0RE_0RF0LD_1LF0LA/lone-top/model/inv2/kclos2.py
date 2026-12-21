# TM-backed window closure over full states (top, trail, ws, d0)
import sys, pickle, time, random, os
exec(open('/home/user/work/inv/full.py').read())
K=int(sys.argv[1]); NMAX=int(sys.argv[2]); P=int(sys.argv[3]); SS=int(sys.argv[4]); NS=int(sys.argv[5]); ITMAX=int(sys.argv[6])
CAP=8; TBK=int(os.environ.get('TBK','2'))
RP={'inc':((0,0),False),'abs':((1,)*6,False),'odd':((0,1,1,1,1,1,1,0,0,0,0),True),'trest':((1,1,1,0,1,1,1,1,1,1,1,0,0,0,0,0,0),False)}
EV={'inc':['inc'],'iiA':['inc','inc','abs'],'ioA':['inc','odd','abs'],'iAT':['inc','abs','trest']}
def captrail(tr):
    out=[]; i=0; tr=list(tr)
    while i<len(tr):
        j=i
        while j<len(tr) and tr[j]==tr[i]: j+=1
        n=j-i
        if tr[i]==1 and n>CAP: n=CAP
        out+= [tr[i]]*n; i=j
    # trailing ones merge with the wall
    while out and out[-1]==1: out.pop()
    # keep at most TB blocks (a block ends at a 0 followed by a run of ones >= 3)
    s=''.join(map(str,out)); blocks=s.split('0110')
    if len(blocks)>TBK+1: s='0110'.join(blocks[:TBK+1]); out=[int(c) for c in s]
    return tuple(out)
def step(st,seq):
    top,trail,ws,d0=st
    for e in seq:
        rp,mk=RP[e]
        r=tm_full(top,trail,list(ws),d0,list(rp),mk)
        if r[0]!='done': raise Flag((e,r[0]))
        top,trail,ws,d0=r[1],captrail(r[2]),r[3],r[4]
    return (top,trail,tuple(ws),d0)
def sym(st):
    top,trail,ws,d0=st; n=len(ws)
    return (('^',top,trail),)+tuple((x,min(i,P),min(n-1-i,SS)) for i,x in enumerate(ws))+(('d',d0),'$')
def windows(s):
    if len(s)<=K: return {s}
    return {s[i:i+K] for i in range(len(s)-K+1)}
def unsym(s):
    s=list(s)
    if s[-1]!='$' or not (isinstance(s[0],tuple) and s[0][0]=='^'): return None
    h=s[0]; d=s[-2]
    if not (isinstance(d,tuple) and d[0]=='d'): return None
    mid=s[1:-2]; n=len(mid)
    for i,x in enumerate(mid):
        if not (isinstance(x,tuple) and len(x)==3 and x[1]==min(i,P) and x[2]==min(n-1-i,SS)): return None
    return (h[1],h[2],tuple(x[0] for x in mid),d[1])
RNG=random.Random(7)
def sample(Wset):
    pre={}
    for x in Wset:
        if len(x)==K: pre.setdefault(x[:-1],[]).append(x[-1])
    starts=[x for x in Wset if len(x)==K and x[0][0]=='^' and x[-1]!='$']
    out=[x for x in Wset if len(x)<=K and x[-1]=='$' and x[0][0]=='^']
    for _ in range(NS):
        s=RNG.choice(starts); L=RNG.randint(4,NMAX)
        while True:
            cs=pre.get(s[-(K-1):],[])
            if not cs: break
            ends=[c for c in cs if c=='$' or (isinstance(c,tuple) and c[0]=='d')]
            if len(s)>=L and ends: cs=ends
            c=RNG.choice(cs); s=s+(c,)
            if c=='$': out.append(s); break
            if len(s)>NMAX+10: break
    return out
# seeds: restart then forced seed events, plus collected words from model runs
st=('TL',(),((3,3),(3,3)),(3,3))
seeds=[st]
for seq in [['inc']*3,['abs'],['inc']*3,['abs','trest']]:
    st=step(st,seq); seeds.append(st)
Wset=set()
for s in seeds[-1:]: Wset|=windows(sym(s))
print('seed',fs(('done',)+seeds[-1][:2]+(list(seeds[-1][2]),seeds[-1][3])))
done=set(); flags={}
for it in range(1,ITMAX+1):
    t0=time.time(); words=sample(Wset); new=set(); n=0
    for s in words:
        u=unsym(s)
        if u is None or s in done: continue
        done.add(s); n+=1
        jumps=[]
        top,trail,ws,d0=u
        V={(3,2):-1,(2,2):0,(3,3):1,(2,3):2}
        low=list(ws)+[d0]
        for Lj in range(1,len(ws)+1):
            part=low[-(Lj+1):]
            if any(x not in V for x in part) or d0==(3,2): break
            wv=0
            for x in part: wv=4*wv+V[x]
            tgt=0
            for x in [2]*Lj+[1]: tgt=4*tgt+x
            if wv<=tgt: jumps.append(('J%d'%Lj,(top,trail,tuple(ws[:len(ws)-Lj])+((2,3),)*Lj,(3,3))))
        for name,seq in list(EV.items())+jumps:
            try:
                r=step(u,seq) if isinstance(seq,list) else step(seq,['inc'])
                for x in windows(sym(r)):
                    if x not in Wset: new.add(x)
            except Flag as e:
                flags.setdefault(str(e.args[0]),[]).append(u)
    tops={}
    for x in Wset:
        if x[0][0]=='^': tops[(x[0][1],x[0][2])]=1
    print('iter',it,'checked',n,'new',len(new),'W',len(Wset),'heads',len(tops),'flags',{k:len(v) for k,v in flags.items()},round(time.time()-t0),flush=True)
    Wset|=new
    pickle.dump((Wset,flags),open('kclos2.pkl','wb'))
    if not new and it>3: break
for k,v in flags.items():
    print(k); [print('   ',fs(('done',)+x[:2]+(list(x[2]),x[3]))) for x in v[:6]]
heads=sorted({(x[0][1],x[0][2]) for x in Wset if x[0][0]=='^'},key=str)
print('heads:'); [print('  ',h) for h in heads[:40]]
