import sys
from sim import *
from parse import *
li=int(sys.argv[1])
tape,p,s,lo,hi=load(li)
print('head',p,s,'lo',lo, 'around head', s_of(tape,p-6,p-1),'|',s_of(tape,p,p+5))
# find engine: try parse from p-2 (head on engine e0 with 1 at p-1)
for st0 in range(4):
    r,toks=lparse_tokens(tape,lo,p-2,st0)
    print('st0',st0,'rem',r,'ntok',len(toks)); 
    if r<=6: print(' far end tokens:',' '.join(toks[-14:])); print(' end cells', s_of(tape,lo,lo+r-1) if r else '')
