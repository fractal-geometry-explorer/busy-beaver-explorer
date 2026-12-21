from explore import *
import sys
exec(open(sys.argv[1]).read())   # defines R, L, nl, nr
WL,WR=int(sys.argv[2]),int(sys.argv[3])
AL,stl=windowed2(L,WL,0);AR,str_=(windowed3(R,H,WR) if "H" in globals() else windowed2(R,WR,1))
S,h=explore(AL,AR)
def showl(q): g,w=stl[q]; return nl[g]+"|"+''.join(map(str,w))
def showr(q): g,w=str_[q]; return ''.join(map(str,w[::-1]))+"|"+nr[g]
print(len(S),len(h))
# shortest failure: BFS depth
def depth(a):
    return len(path(S,a))
hs=sorted(h,key=lambda z:depth(z[0]))
seen=set()
for a,x in hs[:int(sys.argv[4])]:
    for c in path(S,a)[-int(sys.argv[5]):]: print("%c  %s  [%s]"%("ABCDEF"[c[0]],showl(c[1]).rjust(14),showr(c[2])))
    print("fail",x); print()
