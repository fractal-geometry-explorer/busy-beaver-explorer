"""Exact era jumps on a region-memo state of the lockstep product, then the real machine.

  python3 jump2.py IN.pkl OUT.pkl MODE ARGS... --after N
  MODE drain LO HI LEFT : jump whole eras until the entry with count in (LO, HI) is down to about LEFT
  MODE grow K           : jump whole eras until the growing lead (largest entry whose count grows) has about
                          K fewer decimal digits than the largest entry
  MODE none             : no jump
An era is 15 far-end arrivals. After the first 2 eras of the state, the change of every run-length entry over one
era is measured at a phase; the growing entry obeys X -> 9X + c, every other entry changes by a constant d. The jump
of e eras sets X -> 9^e X + c(9^e - 1)/8 and the others to x + e d, which is exact if the era law holds; then the
machine itself runs N arrivals (each printed), and the state is saved. log10 of the steps is carried in a side file
(OUT.pkl.lg) as 81 per era during steady eras (an estimate; in a burst the steps hardly grow)."""
import sys,pickle,time,threading,math,os
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py')
import ratrack as R, eralaw as E
RA=R.RA
sys.set_int_max_str_digits(0)
a=sys.argv[1:]; IN,OUT,MODE=a[0],a[1],a[2]; N=int(a[a.index('--after')+1])
def nd(x): return len(str(x)) if x.bit_length()<16000 else int(x.bit_length()*0.30103)+1
def sh(t): return ' '.join(('w%d'%x[1] if x[1]<10**12 else 'we%d'%(nd(x[1])-1)) if isinstance(x,tuple) else str(x) for x in t)
def go():
    s,_=pickle.load(open(IN,'rb'))
    for k,v in list(s.memo.items()):
        if type(v) is object: s.memo[k]=RA.FAIL
    sys.setrecursionlimit(1000000); s.deadline=time.time()+10**7
    lgS=float(open(IN+'.lg').read()) if os.path.exists(IN+'.lg') else 73459.35
    hist=[]; n=0; jumped=(MODE=='none'); after=0
    while True:
        if len(s.R)==1 and s.d==1:
            s.q,s.d=s.basic(s.L,s.R,1,s.q,s.d,None); n+=1
            if not jumped:
                hist.append([list(x) for x in s.L])
                if len(hist)>=31:
                    A,B=hist[-16],hist[-1]
                    if len(A)==len(B) and all(x[0]==y[0] for x,y in zip(A,B)):
                        dE=[y[1]-x[1] for x,y in zip(A,B)]
                        grow=[k for k in range(len(B)) if dE[k]>0 and B[k][1]>10**12]
                        gi=max(grow,key=lambda k:B[k][1])
                        X0,X1=A[gi][1],B[gi][1]; c=X1-9*X0
                        ok=all(dE[k]==0 or k==gi or dE[k]<0 or B[k][1]<10**12 for k in range(len(B)))
                        if MODE=='drain':
                            lo,hi,left=map(int,a[3:6])
                            ti=[k for k,(sym,cnt) in enumerate(B) if lo<cnt<hi][0]
                            e=(B[ti][1]-left)//(-dE[ti])
                        else:
                            ti=-1
                            K=int(a[3]); top=max(x[1] for x in B)
                            e=max(0,int((nd(top)-K-nd(X1))/math.log10(9)))
                        lim=[(B[k][1]-40*(-dE[k]))//(-dE[k]) for k in range(len(B)) if k!=gi and dE[k]<0 and B[k][1]>=10**4 and not (MODE=='drain' and k==ti)]
                        if lim and min(lim)<e:
                            print('limited by a draining entry:', e, '->', max(0,min(lim)), flush=True); e=max(0,min(lim))
                        small=[k for k in range(len(B)) if k!=gi and dE[k]!=0 and B[k][1]<10**12 and B[k][1]+e*dE[k]<0]
                        print('arrival',n,'growing entry',gi,'digits',nd(X1),'c',c,'deltas',[(k,d) for k,d in enumerate(dE) if d and k!=gi],'eras',e,flush=True)
                        p9=pow(9,e); newX=p9*X1+c*(p9-1)//8
                        for k,d in enumerate(dE):
                            if k==gi: s.L[k][1]=newX
                            elif d and s.L[k][1]>=10**4: s.L[k][1]+=d*e
                        steady = MODE=='drain'
                        lgS += e*math.log10(81) if steady else 0
                        print('jumped %d eras = %d arrivals; growing lead now %d digits; steps ~10^%.1f'%(e,15*e,nd(newX),lgS),flush=True)
                        jumped=True
                    hist=hist[-20:]
            else:
                after+=1
                print(after, sh(E.toks(s.L[1:]))[-230:], flush=True)
                if after>=N:
                    pickle.dump((s,0),open(OUT,'wb')); open(OUT+'.lg','w').write(repr(lgS)); print('saved',OUT,'halted',s.halted); return
            continue
        try:
            s.q=s.E(s.L,s.R,1,s.q,s.d,None); s.d=1
        except (RA.Halt,RA.NonHalt) as ex:
            print('EXC',type(ex).__name__,s.halted); return
threading.stack_size(1024*1024*1024); th=threading.Thread(target=go); th.start(); th.join()
