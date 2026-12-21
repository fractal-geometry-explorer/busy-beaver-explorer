import sys,os,collections,json,multiprocessing as mp
P='/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py'
sys.path.insert(0,P); os.chdir(P)
import fast, frames, gen_twins as g
G={}
def kind(ctx,w5):
    l,r=ctx.split('[F]'); l=l.rjust(12,'0'); r=r.ljust(12,'0')
    if r[0]=='1': return 'halt'
    if w5: ok = l[-3:]=='100' and r[0]=='0' and r[2]=='1'
    else: ok = l[-1]=='0'
    return 'ok' if ok else 'bad'
def one(ab):
    a,b=ab; L=list(G['base']); L[G['pos']],L[G['pos']+1]=a,b
    try: h,out=fast.run_list(G['fa'],L,1e60,events=12)
    except RuntimeError: return a,b,'err',None
    ks=[kind(c,G['w5']) for (_,_,c) in h.fev]
    first='bad' if 'bad' in ks else ('halt' if out=='halt' else 'none')
    return a,b,first,out
if __name__=='__main__':
    pi,ev,pos,A,B=map(int,sys.argv[1:6])
    x,y=g.PAIRS[pi]; fx=frames.info(x)[1]; fy=frames.info(y)[1]
    w5 = fx.endswith('0LE---') or fy.endswith('0LE---')
    h,r,s=fast.run(x,1e45); base=list(h.top[min(ev,len(h.top)-1)][2])
    # sanity: all F-events of the real run are ok
    print('real run kinds',collections.Counter(kind(c,w5) for (_,_,c) in h.fev))
    G.update(fa=fx,base=base,pos=pos,w5=w5)
    jobs=[(a,b) for a in range(0,A,2) for b in range(0,B,2)]
    with mp.Pool(4) as p: res=p.map(one,jobs,chunksize=16)
    c=collections.Counter(r[2] for r in res); print(x,'W5' if w5 else 'W2',dict(c))
    for k in ('halt','bad'):
        cl=sorted({(a%18,b-5*a) for a,b,f,o in res if f==k})
        print(k,'classes',cl)
