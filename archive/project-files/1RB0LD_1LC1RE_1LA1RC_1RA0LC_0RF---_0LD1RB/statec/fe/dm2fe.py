# convert a DM engine config (pickle with 'c' or a raw tuple) to fe checkpoint text
import pickle,sys
st=pickle.load(open(sys.argv[1],'rb')); c=st['c'] if isinstance(st,dict) else st
l,r,q,d=c
def ws(w): return ''.join(map(str,w))
out=['q %d %d'%(q,1 if d=='R' else 0),'stats 0 0 0 0','extra from %s'%sys.argv[1]]
L=[(ws(tuple(reversed(w))),n) for w,n in reversed(l)]
R=[(ws(w),n) for w,n in reversed(r)]
for tag,xs in (('L',L),('R',R)):
    out.append('%s %d'%(tag,len(xs)))
    for w,n in xs: out.append('%s %x'%(w,n))
open(sys.argv[2],'w').write('\n'.join(out)+'\n')
