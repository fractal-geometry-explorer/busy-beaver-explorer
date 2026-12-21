import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
import cjump_wide as cw
cjump=cw.cjump
_lso=cjump.learn_sep_online
def lso(model,before,after,lo):
    old=tuple(model.sepR)
    if after is None or len(before)!=len(after): print('lso skip: size'); return _lso(model,before,after,lo)
    chg=[i+lo for i in range(len(before)) if before[i]!=after[i]]
    f=cjump.Fake(bytearray(before),lo,lo+4,lo+len(before)-5)
    d,pos,sa=model.parse(f,'R',True); x=model.stop['R']
    beyond=[z for z in chg if z>=x]
    if beyond: print('R stop',x,'beyond',beyond[:6], 'n',len(d))
    _lso(model,before,after,lo)
    if tuple(model.sepR)!=old: print('learned',model.sepR)
cjump.learn_sep_online=lso
line=open('s993.txt').read().split()
sim=cjump.sim_from_tapeat('1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA','SNAP %s %s %s %s'%(line[0],line[2],line[1],line[3]))
cjump.Sim=lambda tm,n=0: sim
s,info=cjump.accel('1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA',10**3000,15,warm=0,verbose=1)
print(s.steps,info)
