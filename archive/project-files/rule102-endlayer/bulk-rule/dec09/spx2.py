from load import *
import itertools, collections,sys
M=FastModel(MACHINES[3])
def ecoll(u):
    return any(u[i][1]==3 and u[i][0]%2==0 and u[i+1]==(3,0) for i in range(len(u)-1))
pre=sys.argv[1]; post=sys.argv[2]
for n in range(0,9):
    nb=0;tot=0
    for X in itertools.product((1,3,5,7) if n<=5 else (1,3),repeat=n):
        t=parse(pre+' '+' '.join(map(str,X))+' '+post)
        U=M.G(t)
        if isinstance(U,str): print('HALT',fmt(t)); continue
        tot+=1
        for y in (0,1):
            u=split(U,y)
            if ecoll(u[:-3]): nb+=1; ex=(fmt(t),fmt(u)); break
    print(n,nb,tot, ex if nb else '')
