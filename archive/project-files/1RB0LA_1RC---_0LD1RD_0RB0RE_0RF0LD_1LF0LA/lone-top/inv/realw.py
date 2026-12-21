import sys
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
for k in range(int(ARGS[0])):
    res=step_until_restart(10**9,len(parse_rect()[0])+1 if parse_rect() else 2)
    print(k,res[0],parseW(R[::-1])[0],flush=True)
