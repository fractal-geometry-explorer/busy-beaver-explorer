from chk2 import *
import sys
sys.path.insert(0,'/tmp/w/tw')
import tw
def inc4(c,T):
    if isinstance(c,int): return c+1 if c+1<T else ('g',(c+1)%4)
    return ('g',(c[1]+1)%4)
tw.inc=inc4
def gsym_L(tok):
    s,c=tok
    L4=(c%4) if isinstance(c,int) else c[1]
    if s==1: return 'ev' if L4%2==0 else 'od'
    return 'z' if c==1 else 'zz'
G,st=build_G()
KL,T,WR=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
AL,sl=tw.build(tw.GL,gsym_L,KL,T); AR,sr=windowed2(G,WR,1)
S,h=explore(AL,AR,limit=2000000)
print(KL,T,WR,len(sl),len(sr),len(S),len(h),flush=True)
if len(sys.argv)>4:
    def showr(q):
        g,w=sr[q]; s=st[g]
        return ''.join(map(str,w[::-1]))+"|"+str(s[0])+str(s[1])+(' ns' if s[2] else '')+' p0='+str(s[3])+' c='+str(s[4])+' l4='+''.join(map(str,s[6][::-1]))
    hs=sorted(h,key=lambda z:len(path(S,z[0])))
    for a,x in hs[:1]:
        for c in path(S,a)[-int(sys.argv[4]):]: print("%c %s  [%s]"%("ABCDEF"[c[0]],tw.sh(sl[c[1]],'L').rjust(40),showr(c[2])))
        print("fail",x)
