import sys; sys.setrecursionlimit(100000)
from leanparse import load
from engine import *
F='/home/user/dm/cryptids/BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean'
w,M,S,C,CH=load(F)
E=Engine(M,S)
ok=0
for k in range(46):
    c,i=E.run(CH[k],norm(C[k]))
    good = c is not None and norm(c)==norm(C[k+1])
    ok+=good
    if not good: print('chunk',k,'fail at cmd',i,len(CH[k]))
print('ok',ok); print('glider',qJ(norm(C[46])))
