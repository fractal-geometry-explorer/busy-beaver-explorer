import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
import cjump
cjump.GAPMAX=int(sys.argv[4]) if len(sys.argv)>4 else 40
cjump.SEPMAX=cjump.GAPMAX
_learn=cjump.learn
def learn2(sim,key,nev=64,log=None):
    cjump.ALLOW_GAP=False
    m=_learn(sim,key,nev,log)
    if m is not None:
        r=cjump.room(m,sim)[0]
        if r>=1<<12: return m
    cjump.ALLOW_GAP=True
    m2=_learn(sim,key,nev,log)
    return m2 if m2 is not None else m
cjump.learn=learn2
tm=sys.argv[1]; line=open(sys.argv[2]).read(); tl=float(sys.argv[3])
sim=cjump.sim_from_tapeat(tm,line)
cjump.Sim=lambda tm, n=0: sim
MAXS=int(float(sys.argv[6])) if len(sys.argv)>6 else 10**3000
s,info=cjump.accel(tm,MAXS,tl,warm=0,verbose=int(sys.argv[5]) if len(sys.argv)>5 else 1)
print(s.steps,info)
t=bytes(s.seg(s.lo,s.hi+1)); h=s.head-s.lo
print('TAPE', s.steps, chr(65+s.state), ''.join(map(str,t[:h]))+'|'+''.join(map(str,t[h:])))
