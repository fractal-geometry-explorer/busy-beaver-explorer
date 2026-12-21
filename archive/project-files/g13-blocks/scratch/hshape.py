import sys, itertools, collections
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools.stopmacro import make_stop
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted
M=sys.argv[1]; m=Machine.parse(M); stop=make_stop(4, M.endswith('1RA0RE'))
Rpats=['0 1 1 (11)^x 1 1 1 0 1 1 (11)^y 1 1 1 0 R','0 1 1 (11)^x 1 1 0 1 1 (11)^y 1 1 1 0 R','0 1 1 (11)^x 1 1 1 0 1 1 (11)^y 1 1 0 R','0 1 1 (11)^x 1 1 0 1 1 (11)^y 1 1 0 R']
for s in range(1,5):
    Rpats.append('0 '+'1 '*s+'0 1 1 (11)^y 1 1 1 0 R'); Rpats.append('0 '+'1 '*s+'0 1 1 (11)^y 1 1 0 R')
H=collections.defaultdict(list)
for n in range(0,10):
    for w in itertools.product('01',repeat=n):
        for lead in ('L','0^inf 1'):
            Ls=lead+' '+' '.join(w)
            for Rp in Rpats:
                c=Config.parse(Ls+' E> '+Rp)
                try: f=run(m,c,stop,max_moves=3000,rotate=True)
                except Halted: H[''.join(w)].append((lead,Rp,'halt')); continue
                except Exception: continue
                toks=f.right[1:]
                bad=None
                for a,b in zip(toks,toks[1:]):
                    if a==0 and b==0: bad='00 on the right'
                # block of one 1 after the first block
                seen0=False
                for i in range(len(toks)-2):
                    if toks[i]==0 and toks[i+1]==1 and toks[i+2]==0: bad=bad or '1-block'
                if bad: H[''.join(w)].append((lead,Rp,bad,repr(f)))
# minimal halting suffixes
keys=sorted(H,key=len)
mins=[k for k in keys if not any(k.endswith(j) and j!=k for j in keys)]
for k in mins[:30]: print(repr(k),len(H[k]),H[k][0])
