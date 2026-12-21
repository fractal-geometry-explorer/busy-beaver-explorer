from explore import *
import sys
R={(0,0):0,(0,1):1,(1,1):3,(1,0):4,(2,0):4,(3,0):7,(4,1):1,(4,0):5,(7,1):1,(5,1):2,(5,0):6,(6,0):5}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
best=None
for WL in range(0,int(sys.argv[1])):
  for WR in range(1,int(sys.argv[2])):
    AL,stl=windowed2(L,WL,0);AR,str_=windowed2(R,WR,1)
    S,h=explore(AL,AR,limit=300000)
    print(WL,WR,len(stl),len(str_),len(S),len(h),flush=True)
