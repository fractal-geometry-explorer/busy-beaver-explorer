import sys
from tmplib import *
M=X if sys.argv[1]=='X' else Y
T=parse(M); n=int(sys.argv[2]); lo=int(sys.argv[3]); hi=int(sys.argv[4])
for t,q,h,s,tape in steps(T,n):
    if t>=int(sys.argv[5]): print(t, show(tape,h,q,lo,hi))
