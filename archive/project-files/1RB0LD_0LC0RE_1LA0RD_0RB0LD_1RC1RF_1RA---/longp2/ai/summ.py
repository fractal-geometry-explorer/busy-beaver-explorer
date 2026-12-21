import sys,pickle,collections; sys.path.insert(0,'/tmp/w/ai3')
from ai3 import *
objs=pickle.load(open(sys.argv[1],'rb'))
bad=collections.Counter(); ex={}
for k,(g,start,p,desc) in objs.items():
    for s,tr in g.items():
        for c,o in tr.items():
            for a,ns in o:
                if a in ('HALT','ERR','NEXT'):
                    bad[a]+=1; ex.setdefault(a,(desc,s,c))
print(len(objs),bad)
for a,v in ex.items(): print(a,v)
