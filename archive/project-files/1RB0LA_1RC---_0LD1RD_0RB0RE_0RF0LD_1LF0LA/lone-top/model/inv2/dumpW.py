# dump R (top first) at each restart of the real run: list of runs, pickled
import sys, copy, pickle
NR=int(sys.argv[1]); OUT=sys.argv[2]
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
exec(src)
WS=[[list(x) for x in R[::-1]]]
for rr in range(NR):
    r=step_until_restart(10**10,3)
    if r[0]!='restart': print(r); break
    WS.append([list(x) for x in R[::-1]])
pickle.dump(WS,open(OUT,'wb'))
print(len(WS))
