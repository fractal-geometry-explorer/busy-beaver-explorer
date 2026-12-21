# trace every counter state (s==2,h==0 parse ok) during one round, with top runs of L and R
import sys, copy
RNDX=int(sys.argv[1]); OUTF=sys.argv[2]
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
OUT=[]
def LOG():
    if RND!=RNDX: return
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    OUT.append('%s %s|%s  Lfar=%s  R=%s'%(tp,''.join(N[x] for x in word),N[d0],L[max(0,zi-6):zi][::-1],R[::-1][:4]))
RND=-1
exec(src)
for rr in range(RNDX+1):
    RND=rr
    r=step_until_restart(10**10,3)
open(OUTF,'w').write('\n'.join(OUT)+'\n')
