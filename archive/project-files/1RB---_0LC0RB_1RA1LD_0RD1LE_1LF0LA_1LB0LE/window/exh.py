import sys, random, time; ARGS=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
def gen(L):
    out=[]
    def rec(pref,w):
        if len(pref)==L:
            if w==0: out.append(''.join(pref))
            return
        if abs(w)>L-len(pref): return
        for t in 'abD':
            w2=w+(-1 if t=='D' else 1)
            if w2<=1: rec(pref+[t],w2)
    rec([],-8); return out
Is=['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb']
t0=time.time()
for L in [int(a) for a in ARGS[1].split(',')]:
    fs=gen(L)
    if len(fs)>int(ARGS[2]): random.seed(L); fs=random.sample(fs,int(ARGS[2]))
    worst=(0,None); hist={}
    for f in fs:
        for I in Is:
            v=flush(f+I,20000); k=v if v is not None else 10**9
            hist[k]=hist.get(k,0)+1
            if k>worst[0]: worst=(k,f+'|'+I[0])
    print(L,len(fs),'worst',worst,'hist',sorted(hist.items())[:12],'%.0fs'%(time.time()-t0),flush=True)
