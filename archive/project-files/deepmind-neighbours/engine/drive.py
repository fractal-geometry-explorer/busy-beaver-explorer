import sys,time,pickle
from leanparse import load
from planner import *
w,M,S,C,CH=load('/home/user/dm/cryptids/BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean')
def key(c): return (tuple((w,n) for w,n in c[0]),tuple((w,n) for w,n in c[1]),c[2],c[3])
known={key(norm(C[k])):k for k in C}
start=int(sys.argv[1]); N=int(sys.argv[2])
c=([],[],start,'R') if len(sys.argv)<4 else pickle.load(open(sys.argv[3],'rb')); P=Planner(M,S); set_words(w.values()); t0=time.time(); steprun=0
for it in range(N):
    if key(c) in known: print('it',it,'== DeepMind cfg',known[key(c)],flush=True)
    if qJ(c): print('GLIDER at it',it,P.stats,flush=True); break
    cmd,c=P.next(c)
    if c!='HALT' and it%500==0: c=(compress(c[0]),compress(c[1]),c[2],c[3])
    if c=='HALT': print('HALT at it',it); break
    if cmd[0]=='step': steprun+=1
    else: steprun=0
    if steprun==2000000: print('stuck in single steps at it',it,'size',size(c)); break
    if it%200000==0: pickle.dump(c,open(f'snap_{start}%s.pkl'%('' if len(sys.argv)<4 else 'b')+'','wb'))
    if it%100000==0: print(it,P.stats,'size',size(c),'maxcount',max([n for _,n in c[0]+c[1]] or [0]),round(time.time()-t0),flush=True)
print('end',P.stats, 'size',size(c))
import pickle; pickle.dump(c,open(f'last_{start}.pkl','wb'))
