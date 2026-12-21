from explore import *
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
for WL in range(0,9):
  for WR in range(1,9):
    AL,stl=windowed2(L,WL,0);AR,str_=windowed2(R,WR,1)
    S,h=explore(AL,AR,limit=300000)
    print(WL,WR,len(stl),len(str_),len(S),len(h),flush=True)
