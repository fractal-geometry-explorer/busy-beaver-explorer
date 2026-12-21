import sys,time; sys.path.insert(0,'/tmp/w/ai3')
from ai3 import *
D=int(sys.argv[1]); MAXL=int(sys.argv[2])
objs={}; frontier=[]
def add(O,p,desc):
    key,C=norm(O); k=(key,p)
    if k in objs: return
    objs[k]=(C,p,desc); frontier.append(k)
for r,(encs,ty,nx) in ROWS.items():
    add(compose(r,end_aware(nx,D)),ty,(r,'END'))
lvl=0
t0=time.time()
while frontier and lvl<MAXL:
    lvl+=1; cur=frontier; frontier=[]
    for k in cur:
        B,p,desc=objs[k]
        for r,(encs,ty,nx) in ROWS.items():
            if nx==p: add(compose(r,B),ty,(r,desc))
def flat(d):
    out=[]
    while isinstance(d,tuple) and len(d)==2: out.append(d[0]); d=d[1]
    return ' '.join(out)+' | '+str(d)
print('levels',lvl,'%.0fs'%(time.time()-t0),'total',len(objs),'frontier',len(frontier))
big=sorted(objs.values(),key=lambda v:-len(v[0].g))[:15]
for C,p,desc in big: print(len(C.g),flat(desc))

import pickle; pickle.dump({k:(v[0].g,v[0].start,v[1],v[2]) for k,v in objs.items()},open('/tmp/w/ai3/objs_%d.pkl'%D,'wb'))
