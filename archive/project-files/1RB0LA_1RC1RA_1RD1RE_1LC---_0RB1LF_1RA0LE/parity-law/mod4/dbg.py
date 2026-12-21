from chk import *
import sys
G,st=build_G()
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
WL,WR=int(sys.argv[1]),int(sys.argv[2])
AL,sl=windowed2(L,WL,0); AR,sr=windowed2(G,WR,1)
S,h=explore(AL,AR)
nl="Bk P1 P2 S".split()
def showl(q): g,w=sl[q]; return nl[g]+"|"+''.join(map(str,w))
def showr(q):
    g,w=sr[q]; s=st[g]
    return ''.join(map(str,w[::-1]))+"|"+str(s[0])+str(s[1])+(' ns' if s[2] else '')+' p0='+str(s[3])+' c='+str(s[4])+' l4='+''.join(map(str,s[6][::-1]))
hs=sorted(h,key=lambda z:len(path(S,z[0])))
print(len(S),len(h))
for a,x in hs[:int(sys.argv[3])]:
    for c in path(S,a)[-int(sys.argv[4]):]: print("%c %s  [%s]"%("ABCDEF"[c[0]],showl(c[1]).rjust(12),showr(c[2])))
    print("fail",x)
