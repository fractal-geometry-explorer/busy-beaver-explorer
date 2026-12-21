import sys; sys.path.insert(0,'/mnt/project-files/wc4-merger')
from mtab import one, BIG
def p(v): return BIG if v=='N' else int(v)
for line in open('mtab.out'):
    f=line.split()
    if f[0]!='UNPARSED': continue
    left,y,B,r,nx=f[2],f[3],p(f[4]),p(f[5]),f[6]
    nxt=None if nx=='-' else (nx.split(':')[0],p(nx.split(':')[1]))
    c,res,i,path=one((left,y,B,r,nxt))
    print(res,i,left,y,f[4],f[5],nx,'|',path)
