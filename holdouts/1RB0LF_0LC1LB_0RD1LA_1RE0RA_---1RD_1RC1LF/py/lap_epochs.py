import os
W=os.environ.get('LAP_WORK','/tmp/lap')  # scratch folder holding the compiled c/ programs (see README)
import sys,pickle,json,time; from lap_drive import *
import lap_drive as drive
LOG=open(W+'/epochs.log','a')
def log(*a):
    s=' '.join(str(x) for x in a); print(s[:600]); LOG.write(s+'\n'); LOG.flush()
def shrink(v,base=6000): 
    return v if v<base+12 else base+(v%12)
def replay(b,nl):
    """build tape with shrunk counts, run macro3 nl laps. returns dumps, offsets"""
    c=dict(b); c['n']=shrink(b['n']); c['K']=shrink(b['K'])
    build(c,W+'/_tape.txt')
    ls=run_macro(W+'/_tape.txt',nl)
    halt=[l for l in ls if l.startswith('HALT')]
    return ls,b['n']-c['n'],b['K']-c['K'],halt
def qdumps(ls):
    out=[]
    for i,l in enumerate([l for l in ls if l.startswith('L')]):
        try:
            tail,s,rem=flat(l)
        except Exception as e: continue
        if 'x' not in s and 'y' not in s: out.append((i,l))
    return out
def settle(ls,regime,dn,dK):
    """take the last Q-type dumps, check the regime law on the last three, return analysed state with true counts"""
    q=qdumps(ls)[-4:]
    A=[analyse(l,regime) for i,l in q]
    for x,y in zip(A,A[1:]):
        if regime==1: assert y['n']+ (len(y['T'])-len(x['T']))//3 ==x['n']+1 and y['K']==x['K'], ('law1',x['n'],y['n'],x['K'],y['K'])
        else: assert y['n']+(len(y['T'])-len(x['T']))//3==x['n']-1 and y['K']==x['K']+3, ('law2',x['n'],y['n'],x['K'],y['K'])
    a=A[-1]; a['n']+=dn; a['K']+=dK
    return a
def run(a,epoch,maxepoch):
    while epoch<=maxepoch:
        t0=time.time()
        if a['regime']==1:
            st,fin,fr=hl(a['T'],a['unit'],total=len(a['T'])+6000)
            if st[0]!='EXIT': log('epoch',epoch,'regime 1: no ripple found',st); return a
            R=st[1]; X=R-21-((R-21)%2)
            b=jump_hl(a,X)
            ls,dn,dK,halt=replay(b,90)
            log('epoch',epoch,'regime 1: ripple at lap +%d (%.3e), op %s; middle n=%d (%.3e), K=%d (%.3e), |T|=%d, memo time %.1fs'%(R,R,st[2].split()[5],b['n'],b['n'],b['K'],b['K'],len(b['T']),time.time()-t0))
            if halt: log('HALT during ripple replay',halt[0][:300]); open(W+'/halt_dumps.txt','w').write('\n'.join(ls)); return None
            a=settle(ls,2,dn,dK)
        else:
            st,fin,fr=hl(a['T'],a['unit'],total=len(a['T'])+6000)
            R2=st[1] if st[0]=='EXIT' else None
            if R2 is not None and R2<2*a['n']-200:
                log('epoch',epoch,'regime 2: RIPPLE before exhaustion at lap +%d'%R2); 
                X=R2-21-((R2-21)%2); b=jump_hl(a,X); ls,dn,dK,halt=replay(b,90)
                open(W+'/r2ripple_dumps.txt','w').write('\n'.join(ls))
                if halt: log('HALT during regime-2 ripple replay',halt[0][:300]); return None
                return ('r2ripple',b)
            X=2*(a['n']-60); b=jump_hl(a,X)
            ls,dn,dK,halt=replay(b,400)
            log('epoch',epoch,'regime 2: exhausted after +%d laps (%.3e); K=%d (%.3e), |T|=%d, %.1fs'%(X,X,b['K'],b['K'],len(b['T']),time.time()-t0))
            if halt: log('HALT during exhaustion replay',halt[0][:300]); open(W+'/halt_dumps.txt','w').write('\n'.join(ls)); return None
            a=settle(ls,1,dn,dK); epoch+=1
            log('  -> epoch',epoch,'starts: K=%d (%.3e), n=%d, |T|=%d'%(a['K'],a['K'],a['n'],len(a['T'])))
        pickle.dump((a,epoch),open(W+'/epoch_state.pkl','wb'))
    return a
if __name__=='__main__':
    if len(sys.argv)>2 and sys.argv[2]=='resume': a,ep=pickle.load(open(W+'/epoch_state.pkl','rb'))
    else:
        L=[l for l in open(W+'/start2.txt')]; a=analyse(L[1],1); ep=2
    run(a,ep,int(sys.argv[1]))
