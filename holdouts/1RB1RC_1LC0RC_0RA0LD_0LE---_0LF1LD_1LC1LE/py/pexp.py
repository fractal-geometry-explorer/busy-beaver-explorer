"""Perturbed runs: change one block of a real bounce-time tape by a random delta and run c/wallmeet (built as ./wallmeet
in the current directory) to LIM bounces; prints per run: bounce, delta, halted, exposures 00, exposures 01, of those
the exposures of walls that had been first (00, 01), meetings.
usage: python3 pexp.py SEED N LIM DELTAS   e.g. python3 pexp.py 3 60 1e12 -4,-2,-1,1,2,4"""
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import psim,random,subprocess,os,sys,collections,tempfile
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); LIM=sys.argv[3]; deltas=[int(x) for x in sys.argv[4].split(',')]
snaps={}
allb=[]
psim.run(60000,log=lambda nb,t: (allb.append(nb), snaps.__setitem__(nb,list(t))) if nb>2000 and random.random()<0.05 else None)
targets=random.sample(sorted(snaps),min(N,len(snaps)))
R=collections.Counter()
for b in targets:
    if b not in snaps: continue
    t=snaps[b]; blocks=[i for i,x in enumerate(t) if isinstance(x,int)]
    i=random.choice(blocks); d=random.choice(deltas)
    if t[i]+d<1: continue
    t=list(t); t[i]+=d
    dd=tempfile.mkdtemp(dir='/tmp')
    open(dd+'/state.txt','w').write('%d 1 0 0\n%s \n'%(b,' '.join(str(x) if isinstance(x,int) else '.'+x for x in t)))
    out=subprocess.run(['./wallmeet',LIM],env=dict(os.environ,LR_CKPT=dd,THR='-2',MC='6'),capture_output=True,text=True).stdout
    halt='HALT' in out; e01=out.count('EXPOSE 01'); e00=out.count('EXPOSE 00'); w00=out.count('EXPOSE 00 wasfirst'); w01=out.count('EXPOSE 01 wasfirst'); m=out.count('EVENT')
    R[(d, 'halt' if halt else ('exp01' if e01 else 'clean'))]+=1; R['E00']+=e00; R['E01']+=e01; R['meet']+=m
    subprocess.run(['rm','-rf',dd]); print(b,d,halt,e00,e01,w00,w01,m,flush=True)
for k,v in sorted(R.items(),key=str): print(k,v)
