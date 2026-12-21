from explore import *
import sys
exec(open(sys.argv[1]).read())
for WL in range(0,int(sys.argv[2])):
  for WR in range(1,int(sys.argv[3])):
    AL,stl=windowed2(L,WL,0);AR,str_=windowed3(R,H,WR)
    S,h=explore(AL,AR,limit=300000)
    print(WL,WR,len(stl),len(str_),len(S),len(h),flush=True)
