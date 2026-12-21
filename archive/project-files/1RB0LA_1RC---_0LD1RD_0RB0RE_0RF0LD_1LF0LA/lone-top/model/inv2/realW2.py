import sys, copy
NR=int(sys.argv[1])
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
exec(src)
def fmt(g):
    return str(g)
def fmt_old(g):
    for k in range(1,300):
        if 2*4**k-3==g: return 'q%d'%k
    if g<10**6: return str(g)
    import math
    return 'B(2^%.2f)'%math.log2(g)
for rr in range(NR):
    pw,why=parseW(R[::-1])
    if pw is None: print(rr,'unparsed',why); 
    else: print(rr,' | '.join(' '.join(fmt(g) for g in p) for p in pw))
    r=step_until_restart(10**9,3)
    if r[0]!='restart': print(r); break
