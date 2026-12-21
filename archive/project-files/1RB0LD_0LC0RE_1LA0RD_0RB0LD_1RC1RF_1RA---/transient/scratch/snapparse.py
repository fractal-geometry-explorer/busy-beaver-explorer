import sys
from parse import *
from lrle import rle
lines=open(sys.argv[1]).read().split('\n')
for li in map(int,sys.argv[2].split(',')):
    x=lines[li].split(); lo=int(x[2]); B=int(x[3]); cells=x[6]
    tape={lo+i:1 for i,c in enumerate(cells) if c=='1'}
    from sim import s_of, rtok
    r,toks=lparse_tokens(tape,lo,B-2,0)
    print(li,'rem',r,'end',s_of(tape,lo,lo+r-1),'| L:',rle(toks)[-160:])
    print('   R:',rtok(s_of(tape,B,lo+len(cells)-1))[:80])
