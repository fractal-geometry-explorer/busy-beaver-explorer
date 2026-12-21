from explore import *
import sys
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
WL,WR=int(sys.argv[1]),int(sys.argv[2])
AL,stl=windowed2(L,WL,0);AR,str_=windowed2(R,WR,1)
S,h=explore(AL,AR)
nl="Bk P1 P2 S".split(); nr="Bk O1 O2 Z1 Ze Zo".split()
def showl(q): g,w=stl[q]; return nl[g]+"|"+''.join(map(str,w))
def showr(q): g,w=str_[q]; return ''.join(map(str,w[::-1]))+"|"+nr[g]
print(len(S),len(h))
for a,x in h[:int(sys.argv[3])]:
    for c in path(S,a)[-int(sys.argv[4]):]: print("%c  %s  [%s]"%("ABCDEF"[c[0]],showl(c[1]).rjust(12),showr(c[2])))
    print("fail",x); print()
