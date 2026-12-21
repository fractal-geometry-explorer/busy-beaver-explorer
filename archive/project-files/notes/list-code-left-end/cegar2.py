import sys, pickle, subprocess, os
sys.argv=[sys.argv[0],'1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC','x']+sys.argv[1:]
src=open('cegar.py').read().split("pk=tag+'.pkl'")[0]
exec(src)
LF=sys.argv[8]
L,R=pickle.load(open(tag+'.pkl','rb'))
for it in range(100):
    R.write(tag+'R2.dfa')
    out=subprocess.run(['./dfa_ctl',M_,str(K),LF,tag+'R2.dfa',SEED,'150000000'],env=dict(os.environ,MISSMODE='1'),capture_output=True,text=True).stdout
    miss=[l.split()[1:] for l in out.splitlines() if l.startswith('MISS ')]
    last=[l for l in out.splitlines() if not l.startswith('  ') and not l.startswith('MISS ')]
    lm=[m for m in miss if m[0]=='0']
    print(it,len(R.inv),last[-2:],'leftmiss',len(lm),flush=True)
    if lm: print('LEFT VIOLATION', lm[:5]); break
    if not miss: print(out[-4000:]); break
    for side,st,b in miss: R.addb(int(st),int(b))
