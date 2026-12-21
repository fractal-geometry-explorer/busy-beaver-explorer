from explore import *
import sys
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
for WL in range(0,7):
  for WR in range(0,7):
    AL,stl=windowed(L,WL);AR,str_=windowed(R,WR)
    S,h=explore(AL,AR,limit=200000)
    print(WL,WR,len(stl),len(str_),len(S),len(h),flush=True)
