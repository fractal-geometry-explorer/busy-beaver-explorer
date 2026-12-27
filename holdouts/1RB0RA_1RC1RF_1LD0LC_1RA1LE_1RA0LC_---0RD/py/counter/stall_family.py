"""Do the sweeping counters and the stalled forms together form a closed family? (sixth pass, continued)
stall_family.py SAMPLES WORKERS SEED [MINUTES]
Two kinds of step, repeated until nothing new appears:
  sweeping class -> every overflow phase crossed by a marker, exhaustively (family.py)
  stalled zone   -> SAMPLES random short tapes (stall_ends.py) driven to the end of the stall, then swept
The second kind is a sample: how a stall ends depends on the number in the right part."""
import sys,time,random,collections
from concurrent.futures import ProcessPoolExecutor
import family as F
from stall_ends import case
def cross_all(n,mem):
    F.MEMBERS[n]=mem
    for z in mem: F.CLASS[z]=n
    tl=list(dict.fromkeys(x for z in mem for x in F.over(z))); out=[]
    for x in tl:
        v,cl,c=F.one(x)
        if v=='CYCLE' and cl is None: cl,_=F.register(c)
        out.append((v,cl,F.MEMBERS.get(cl)))
    return 'cross',n,out
def _limit():
    import resource
    resource.setrlimit(resource.RLIMIT_AS,(3<<30,3<<30))     # 3 GB per worker: a runaway sample is refused, not the run
def end_one(a):
    try: a,v,w,t,lg=case(a)
    except MemoryError: return 'end',a,('MEMORY over 3 GB',None,None)
    if t is None: return 'end',a,(v,None,None)
    v,cl,c=F.cyc(t,700)
    if v=='CYCLE' and cl is None: cl,_=F.register(c)
    return 'end',a,(v,cl,F.MEMBERS.get(cl))
if __name__=='__main__':
    S,W,rnd=int(sys.argv[1]),int(sys.argv[2]),random.Random(int(sys.argv[3])); lim=60*float(sys.argv[4]) if len(sys.argv)>4 else 1e9
    T0=time.time(); v,cl,c=F.cyc(F.start('101110111011101110',5)); n0,_=F.register(c)
    classes={n0:F.MEMBERS[n0]}; stalled={}; todo=[('c',n0)]; res=collections.defaultdict(collections.Counter)
    for z in ('001110011011001110','001110011011101110','0011010110'): stalled[z]='tower'; todo.append(('s',z))
    def note(src,v,cl,mem):
        if v=='CYCLE':
            if cl not in classes: classes[cl]=mem; todo.append(('c',cl))
            res[src]['same' if src==cl else cl]+=1
        elif v=='STALL':
            if cl not in stalled: stalled[cl]=src; todo.append(('s',cl))
            res[src]['stalled '+cl]+=1
        else: res[src][v[:60]]+=1
    with ProcessPoolExecutor(W,initializer=_limit) as ex:
        while todo and time.time()-T0<lim:
            fs=[]; now,todo=todo,[]
            for k,z in now:
                if k=='c': fs.append(ex.submit(cross_all,z,classes[z]))
                else:
                    for _ in range(S):
                        b1,b2=rnd.randint(12,16),rnd.randint(13,18); k_=int(1.585*(b1+b2))+rnd.randint(0,4)
                        fs.append(ex.submit(end_one,(z,b1,b2,k_,rnd.randint(2,2**k_))))
            for f in fs:
                kind,src,o=f.result()
                if kind=='cross':
                    for x in o: note(src,*x)
                else:
                    note(src[0],*o)
                    if o[0] not in ('CYCLE','STALL'): print('refused',src,o[0][:70],flush=True)
            print('%.0fs round done: %d sweeping classes, %d stalled zones, %d new'%(time.time()-T0,len(classes),len(stalled),len(todo)),flush=True)
    for z in classes: print('sweeping',z,'(%d phases)'%len(classes[z]),dict(res[z]) if res[z] else 'not treated')
    for z in stalled: print('stalled ',z,dict(res[z]) if res[z] else 'not treated')
    print('CLOSED' if not todo else 'NOT CLOSED: %d waiting'%len(todo))
