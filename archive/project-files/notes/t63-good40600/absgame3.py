"""Window game, level 2: r0 (long, weighted) . r1 (short exact, or symbolic long with both ends in the window) .
short runs . wall (first long run after r1).  Tail beyond the wall: returns only by a left sweep across the wall,
or eats the wall (options below).  r1 long is concretized either huge or at its smallest long length (nondeterminism
covering 'r1 has been eaten down to the threshold')."""
import sys, itertools, time
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py')
from rsim import Sim
from absgame import bruns, mk
from collections import deque
T=8; TW=int(__import__('os').environ.get('TW','12')); OFF=8; BIGS=(4000,8004)
CAP=int(__import__('os').environ.get('CAP','2')); ODDONLY=1; WALLSMALL=1; TAILMENU=[((),r) for r in range(4)]+[((a,),r) for a in range(1,TW) for r in range(4)]; MAXIDX=int(sys.argv[3]) if len(sys.argv)>3 else 7

def wall_idx(rr):
    for i in range(2,len(rr)):
        if rr[i][1]>=TW: return i
    return None
def big_idx(rr):
    for i in range(len(rr)-1,1,-1):
        if rr[i][1]>=1000: return i
    return None

def key_of(rr):
    w=wall_idx(rr)
    ks=[('L',rr[0][0],rr[0][1]%4)]
    last=w if w is not None else len(rr)-1
    for i in range(1,last+1):
        b,n=rr[i]
        if i==w: ks.append(('W',b,n%4))
        elif i==1 and n>=T: ks.append(('S',b,n%4))
        else: ks.append((b,n))
    if w is None: ks.append(('END',))
    return tuple(ks)

def small_long(res,t=None):
    n=t or T
    while n%4!=res: n+=1
    return n

def concretes(ks):
    """variants: each S big or small; the wall big, or small followed by menu content and a new big wall."""
    Sidx=[i for i,x in enumerate(ks) if x[0]=='S']
    widx=[i for i,x in enumerate(ks) if x[0]=='W']
    wopts=[None]
    if widx and WALLSMALL: wopts+=list(TAILMENU)
    for schoice in itertools.product(('big','small'),repeat=len(Sidx)):
        for wo in wopts:
            out=[]
            for big in BIGS:
                rl=[]; sc=dict(zip(Sidx,schoice))
                for i,x in enumerate(ks):
                    if x[0]=='END': continue
                    if x[0]=='L': rl.append((x[1],big+x[2]))
                    elif x[0]=='W':
                        if wo is None: rl.append((x[1],big+x[2]))
                        else:
                            rl.append((x[1],small_long(x[2],TW)))
                            b=x[1]^((small_long(x[2],TW)-1)&1)
                            mid,res=wo
                            for n in mid: rl.append((b,n)); b=b^((n-1)&1)
                            rl.append((b,big+res))
                    elif x[0]=='S': rl.append((x[1], big+x[2] if sc[i]=='big' else small_long(x[2])))
                    else: rl.append(x)
                out.append(rl)
            yield (schoice,wo),out

def run(rl, mode, maxmoves=200000):
    if mode=='TRIP': s=mk(rl,0,0,0)
    else:
        w=big_idx(rl); s=mk(rl,w,OFF,0); s.st=1 if s.h==0 else 2
        if s.R: s.R[-1][0]^=1   # the sweep from the far right has flipped the rest of the wall
    r00=rl[0][1]
    for mv in range(maxmoves):
        if s.st in (0,1) and s.h==1 and all(x[0]==0 and x[1]==1 for x in s.L): return ('BAD',)
        if not s.step(): return ('HALT',)
        if s.at_left():
            rr=bruns(s); return ('TRIP',key_of(rr),rr[0][1]-r00)
        if s.st in (0,1,4):
            rr=bruns(s); w=big_idx(rr)
            if w is not None:
                wl=sum(n for _,n in rr[:w])+s.lo
                if s.pos>=wl+OFF+6: return ('EXIT',key_of(rr),rr[0][1]-r00)
    return ('LOOP',)

def succ(ks, mode):
    out=[]
    for var,rls in concretes(ks):
        res=[run(rl,mode) for rl in rls]
        if res[0]!=res[1]: out.append(('INCONS',var,res))
        else: out.append(res[0])
    return out

def eat_opts(ks, opt):
    w=len(ks)-1
    if ks[w][0]!='W': return
    if ODDONLY and w%2==0: return
    if w>=MAXIDX: yield 'DEEP'; return
    pre=list(ks[:w]); wb=ks[w][1]
    if opt=='canon':
        rems=[(7,)] ; mids=[(1,)]
    elif opt=='rem':
        rems=[(l,) for l in range(1,T)]; mids=[(1,),()]
    else:
        rems=[(l,) for l in range(1,T)]; mids=[()]+[(a,) for a in range(1,T)]+[(a,b) for a in range(1,4) for b in range(1,4)]
    for (l,) in rems:
        for mid in mids:
            for res in range(4):
                runs=[]; b=wb
                for n in (l,)+mid:
                    runs.append((b,n)); b=b^((n-1)&1)
                runs.append(('W',b,res))
                yield tuple(pre+runs)

def main():
    ntrip=int(sys.argv[1]); opt=sys.argv[2]
    s=Sim(); s.st=3; t=0
    while True:
        if s.at_left():
            t+=1
            if t==ntrip: break
        s.step()
    k0=('TRIP',key_of(bruns(s))); print(k0)
    seen={k0}; dq=deque([k0]); edges=[]; probs=[]; t0=time.time()
    while dq:
        k=dq.popleft(); kind,ks=k
        if kind=='TRIP': outs=succ(ks,'TRIP')
        elif kind=='EXIT':
            outs=succ(ks,'RET')
            if opt!='none':
                for e in eat_opts(ks,opt):
                    if e=='DEEP': probs.append((('DEEP',),k))
                    else: outs.append(('EAT',e))
        else: outs=succ(ks,'RET')
        for o in outs:
            if o[0] in ('TRIP','EXIT') and sum(1 for x in o[1][2:] if isinstance(x[0],int))>CAP:
                probs.append((('CAP',),k,o[1])); continue
            if o[0] in ('TRIP','EXIT'): v=(o[0],o[1]); w=o[2]
            elif o[0]=='EAT': v=('RK',o[1]); w=0
            else:
                probs.append((o,k)); continue
            edges.append((k,v,w))
            if v not in seen: seen.add(v); dq.append(v)
        if len(seen)>100000: print('too many'); break
    print(len(seen),'states',len(edges),'edges',len(probs),'problems','%.0fs'%(time.time()-t0))
    import pickle; pickle.dump(seen,open('seen3_%s.pkl'%opt,'wb'))
    from collections import Counter
    print(Counter((p[0][0],p[0][1] if p[0][0]=='INCONS' else '') for p in probs))
    for p in probs[:6]: print('  ',p)
    nodes=list(seen); idx={n:i for i,n in enumerate(nodes)}
    E=[(idx[u],idx[v],w) for u,v,w in edges]
    d=[0]*len(nodes); pred=[-1]*len(nodes)
    for it in range(len(nodes)+1):
        ch=-1
        for u,v,w in E:
            if d[u]+w<d[v]: d[v]=d[u]+w; pred[v]=u; ch=v
        if ch<0: break
    if ch<0: print('NO negative cycle; min potential',min(d))
    else:
        x=ch
        for _ in range(len(nodes)): x=pred[x]
        cyc=[x]; y=pred[x]
        while y!=x: cyc.append(y); y=pred[y]
        print('NEGATIVE cycle, length',len(cyc))
        for c in reversed(cyc[-30:]): print('   ',nodes[c])
if __name__=='__main__': main()
