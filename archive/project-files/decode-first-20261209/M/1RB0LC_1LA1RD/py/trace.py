from sim import *
import sys
N=int(sys.argv[1]); a=int(sys.argv[2])
def show(k,tape,h,s,lo,hi):
    if k>=a:
        cells=''.join(str(tape.get(x,0)) for x in range(lo-1,hi+2))
        j=h-lo+1
        print(k,cells[:j]+'ABCDEF'[s]+cells[j:])
run(N,show)
