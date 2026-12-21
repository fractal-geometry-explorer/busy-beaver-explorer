import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
W=eval(ARGS[0])  # list of packets: [[g1,g2..],[..]]
Rt=SEED[:]
for p in W:
    for g in p: Rt+=[[0,g],[1,6]]
    Rt+=TAIL
L=copy.deepcopy(L0); s,h=s0,h0; R=[list(x) for x in Rt][::-1]
def rw(n=10):
    out=[]
    for a,b in R[::-1][:n]: out.append(('0^%d'%b) if a==0 else ('|' if b==6 else '1^%d'%b))
    return ' '.join(out)
def lw(zi,n=40):
    return ' '.join(('0^%d'%b if a==0 else '1^%d'%b) for a,b in L[max(0,zi-n):zi])
macro=0; lastn=3; lastkey=None
while macro<int(float(ARGS[1])):
    macro+=1
    if s==2 and h==0:
        if try_jump():
            word,d0,tp,zi=parse_rect(); n=len(word)+1
            dg=''.join(NAME[d] for d in [d0]+word[::-1])
            key=(n,)
            print(macro,'n=%d'%n,'dig(low..top)=%s'%dg,' l0[..]:',lw(zi),' R:',rw())
            if lastn==2 and n==3: print('RESTART'); break
            lastn=n; continue
    t=T[(s,h)]
    if t is None: print('HALT'); break
    w,d,nq=t
    if nq==s:
        a,b=(R,L) if d==1 else (L,R); cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
