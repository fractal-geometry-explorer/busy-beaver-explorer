# k-testable closure search over generalised counters (ws,d0) under the 4 events
import sys, pickle, itertools, time
exec(open('/home/user/work/model/roundsim.py').read())
K=int(sys.argv[1]); NMAX=int(sys.argv[2]); P=int(sys.argv[3]); SS=int(sys.argv[4])
E1={'inc':((0,0),False),'abs':(M6,False),'odd':(ODD,True),'trest':(TREST,False)}
EV={'inc':['inc'],'iiA':['inc','inc','abs'],'ioA':['inc','odd','abs'],'iAT':['inc','abs','trest']}
def event_seq(w,d0,seq):
    for e in seq:
        rp,mk=E1[e]; r=event(w,d0,rp,mk)
        if r[0]!='done': raise Flag(('res',r[0]))
        w,d0=r[1],r[2]
    return ('done',w,d0)
def sym(w,d0):
    n=len(w); return ('^',)+tuple((x,min(i,P),min(n-1-i,SS)) for i,x in enumerate(w))+(('d',d0),'$')
def windows(s):
    if len(s)<=K: return {s}
    return {s[i:i+K] for i in range(len(s)-K+1)}
seeds=[([(3,3),(3,3)],(3,3))]
for fn in sys.argv[5:]:
    seeds+= [(list(a),b) for a,b in pickle.load(open(fn,'rb'))]
Wset=set()
for w,d in seeds: Wset|=windows(sym(w,d))
def enum(Wset,nmax):
    # words s starting '^' ending '$' all of whose K-windows in Wset (short words: whole in Wset)
    pre={}
    for x in Wset:
        if len(x)==K: pre.setdefault(x[:-1],[]).append(x[-1])
    out=[x for x in Wset if len(x)<K or (x[0]=='^' and x[-1]=='$')]
    stack=[x for x in Wset if len(x)==K and x[0]=='^' and x[-1]!='$']
    while stack:
        s=stack.pop()
        if len(s)>nmax+3: continue
        for c in pre.get(s[-(K-1):],[]):
            t=s+(c,)
            if c=='$': out.append(t)
            else: stack.append(t)
    return out
import random
RNG=random.Random(5); NS=int(__import__('os').environ.get('NS','20000'))
def enum_sample(Wset,nmax):
    pre={}
    for x in Wset:
        if len(x)==K: pre.setdefault(x[:-1],[]).append(x[-1])
    starts=[x for x in Wset if len(x)==K and x[0]=='^' and x[-1]!='$']
    out=[x for x in Wset if len(x)<K or (x[0]=='^' and x[-1]=='$')]
    for _ in range(NS):
        s=RNG.choice(starts); L=RNG.randint(4,nmax)
        while True:
            cs=pre.get(s[-(K-1):],[])
            if not cs: break
            ends=[c for c in cs if c=='$' or (isinstance(c,tuple) and c[0]=='d')]
            if len(s)>=L and ends: cs=ends
            c=RNG.choice(cs); s=s+(c,)
            if c=='$': out.append(s); break
            if len(s)>nmax+10: break
    return out
def unsym(s):
    s=list(s)[1:-1]; d=s.pop(); 
    if not (isinstance(d,tuple) and d[0]=='d'): return None
    if any(isinstance(x,tuple) and x and x[0]=='d' for x in s): return None
    n=len(s)
    for i,x in enumerate(s):
        if x[1]!=min(i,P) or x[2]!=min(n-1-i,SS): return None
    return [x[0] for x in s],d[1]
done=set(); flags={}
it=0
while True:
    it+=1; new=set(); words=enum_sample(Wset,NMAX); t0=time.time(); n=0
    for s in words:
        u=unsym(s)
        if u is None or s in done: continue
        done.add(s); n+=1; w,d0=u
        for name,seq in EV.items():
            try:
                r=event_seq(w,d0,seq)
                if r[0]!='done': raise Flag(('res',r[0]))
                for x in windows(sym(r[1],r[2])):
                    if x not in Wset: new.add(x)
            except (Flag,AssertionError,KeyError,IndexError,TypeError) as e:
                flags.setdefault(name,[]).append((tuple(w),d0,str(e)[:80]))
    print('iter',it,'words',len(words),'checked',n,'new windows',len(new),'flags',{k:len(v) for k,v in flags.items()},round(time.time()-t0),flush=True)
    if not new or flags: break
    Wset|=new
    if it>60: break
pickle.dump((Wset,flags),open('kclos_%d_%d_%d_%d.pkl'%(K,NMAX,P,SS),'wb'))
for k,v in flags.items():
    print(k); [print('  ',x) for x in v[:8]]
