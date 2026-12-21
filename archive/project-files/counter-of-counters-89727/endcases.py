import sys; sys.path.insert(0,'.')
from group_macro import *
import collections, subprocess
N0,NMAX,K=874000000,'874900000',7000
p=subprocess.Popen(['/tmp/tmrun',M,NMAX,'at','B','R','1000000000'],stdout=subprocess.PIPE,text=True)
last=None
for line in p.stdout:
    if line[:1].isdigit() and int(line.split()[0])>=N0: last=frame_from_tmrun_line(cells_of(line)); break
p.kill()
gs,Y=cs_from_bright(*last)
cases=collections.Counter(); ex={}; BR=collections.Counter()
for k in range(K):
    r=core(gs)
    BR[r[0]]+=1
    if r[0]=="ok":
        g0=r[1]; ys=ystr(Y)
        gs,Y,st=end_transition(g0,Y)
        if ys=='_' or ys[:-1]=='01'*(len(ys[:-1])//2): kind='normal'
        else:
            # count groups consumed/produced
            key=(fmt(list(reversed(g0[:2]))), ys[:16], '->', fmt(list(reversed(gs[:3]))), ystr(Y)[:16], len(ys)-len(ystr(Y)))
            kk=(tuple(g0[:2]),)
            cases[key]+=1
    elif r[0]=='overflow':
        _,pre,g=r; gs,Y,st=overflow(pre,g,Y); print('overflow',k)
    elif r[0]=='Eend':
        _,P,rr=r
        reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
        ng,Y2,st=local(reading,4,Y,ctxleft=len(rr)>2)
        cases[('Eend',P,fmt(list(reversed(rr[:2]))),ystr(Y)[:16],'->',fmt(list(reversed((ng+rr[2:])[:4]))),ystr(Y2)[:16])]+=1
        gs=ng+rr[2:]; Y=Y2
    else: print('stuck',k); break
for c,n in sorted(cases.items(),key=lambda x:-x[1])[:60]: print(n,c)
print(len(cases), BR, k)
