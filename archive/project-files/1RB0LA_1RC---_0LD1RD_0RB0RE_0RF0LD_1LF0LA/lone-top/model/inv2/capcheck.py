# capacity check: at the first visit to each marker gap (state C over d0, R = 0^g 1^6 ...),
# find splits Q|ws with 3 not in Q, ok(ws+[lowc d0]) and 3(wv(ws+[d0])+K) < 2(4^(|ws|+1)-1), K=(g-1)/2
import sys, copy, collections
NR=int(sys.argv[1]); OUT=sys.argv[2]
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
SEEN=set(); REC=[]
def LOG():
    if len(R)<2 or R[-1][0]!=0: return
    key=(RND,len(R))
    if key in SEEN: return
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    SEEN.add(key)
    REC.append((RND,tp,list(word),d0,R[-1][1],tuple(R[-2]),len(R)))
RND=-1
exec(src)
RND=0
import pickle
for rr in range(NR):
    RND=rr
    r=step_until_restart(10**10,3)
    print('round',rr,r,len(REC),flush=True)
    if r[0]!='restart': break
pickle.dump(REC,open(OUT,"wb"))
