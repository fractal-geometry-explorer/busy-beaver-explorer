"""The 16-letter phase words that the cycles of prefixorbits.py send to units 1..M (all starts for M <= 2, random starts
above).  usage: python3 cyclewords.py state.pkl M SECONDS SEED out.pkl"""
import sys,os,itertools,collections,random,pickle,time
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
src=open(os.path.join(here,'prefixorbits.py')).read(); src=src[:src.index("known = {}; end = coll")]
__file__=os.path.join(here,'prefixorbits.py'); exec(src)
NN=16; tmax=float(sys.argv[3]); random.seed(int(sys.argv[4]))
# record arrivals: patch visit with a log of (cluster index, state) for left arrivals over wide gaps
words=[set() for _ in range(m+1)]
def run(cl,gap):
    """follow to the repeating normal form, then two rounds of the cycle, collecting the 16-letter words at each unit"""
    seen={}; i=0
    while norm(cl,gap) not in seen and i<3000:
        seen[norm(cl,gap)]=i; i+=1
        try: r=visit(cl,gap)
        except Exception as e: return 'halt'
        if r is None: return 'none'
        cl,gap,_=r
    if i>=3000: return 'long'
    P=i-seen[norm(cl,gap)]
    if len(cl)!=m+1: return 'fewer'
    g0=gap; key=(cl,norm(cl,gap)); 
    if key in done: return done[key]
    h=['']*(m+2); per=0
    while per<2 or min(len(x) for x in h[1:m+1])<2*NN:
        c0=norm(cl,gap)
        for _ in range(P):
            hd=(len(cl)-1,'R',2 if cl[-1][-1]==0 else 1)
            while hd is not None:
                k,sd,s=hd
                if sd=='L' and gap[k-1]>=FARG:
                    j=1+sum(1 for q in range(k-1) if gap[q]>=FARG)      # which unit: number of wide gaps to the left
                    h[j]+='A' if s==0 else 'x'
                cl,gap,hd=step(cl,gap,*hd)
        per+=1
        if per>40: break
    for j in range(1,m+1):
        for i in range(len(h[j])-NN+1): words[j].add(h[j][i:i+NN])
    d=tuple((a-b)//per for a,b in zip(gap,g0)); done[key]=d
    return d
done={}; end=collections.Counter(); t0=time.time(); n=0
alls=[(e,)+u for e in edges for u in itertools.product(U,repeat=m)]
if len(alls)*2**m<3000: it=((c,g) for c in alls for g in itertools.product(range(4),repeat=m))
else: it=((random.choice(alls),tuple(random.randrange(4) for _ in range(m))) for _ in itertools.count())
for c,g in it:
    if time.time()-t0>tmax: break
    if not all(t.par_ok(c[i][-1],c[i+1][0],B+g[i]) for i in range(m)): continue
    end[run(c,tuple(B+x for x in g))]+=1; n+=1
print('m',m,'starts',n,'drifts',end.most_common(14)); print('   words of length 16 at unit 1..m',[len(w) for w in words[1:]])
pickle.dump(words[1:],open(sys.argv[5],'wb'))
