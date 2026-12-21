from chk import *
import sys
G,st=build_G()
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
for WL in range(0,int(sys.argv[1])):
  for WR in range(1,int(sys.argv[2])):
    AL,_=windowed2(L,WL,0); AR,sr=windowed2(G,WR,1)
    S,h=explore(AL,AR,limit=500000)
    print(WL,WR,len(sr),len(S),len(h),flush=True)
