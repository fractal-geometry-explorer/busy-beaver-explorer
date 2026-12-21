import sys, copy
RNDX=int(sys.argv[1])
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
LAST=[None]
def LOG():
    if RND!=RNDX: return
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    if len(word)==0 and d0==3: print("EXH", tp, "R", R[::-1][:3], "L", L[:zi+1][::-1][:40])
RND=-1
exec(src)
for rr in range(RNDX+1):
    RND=rr; step_until_restart(10**10,3)
sys.exit()
print(tp,'R',Rr)
print('L (near head first):',Lr[::-1][:40])
