import sys,time,pickle
sys.path.insert(0,'.')
from walker import Walker
from loadfs import load,to_stacks
SRC='1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---'
class Rec(Exception): pass
def cb(w,d):
    if d==-1: raise Rec()
Lr,Rr,mode=load(sys.argv[1],int(sys.argv[2])); L,R,side,q=to_stacks(Lr,Rr,mode)
w=Walker(SRC,L,0,R,ord(q)-65); w.cur=w.pop(side)
try:
    r=w.run(maxiter=int(5e7),onrecord=cb); print('no record',r,w.nstep)
except Rec:
    # state after the step that brought the head to the new leftmost cell: w.q; head about to pop from empty L (cell 0)
    print('left record at nstep',w.nstep,'state',chr(65+w.q),'L entries',len(w.S[0]),'R entries',len(w.S[1]))
    pickle.dump((w.S[0],w.S[1],w.q),open(sys.argv[3],'wb'))
