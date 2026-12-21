import sys, itertools, collections
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/py')
from listmap import tm_next
from multiprocessing import Pool
vals=list(range(2,int(sys.argv[2])+1,2)); L=int(sys.argv[1])
def job(x):
    z=tm_next(list(x),10**7)
    return x, (z if isinstance(z,str) else 'list')
if __name__=='__main__':
    C=collections.Counter(); bad=[]
    lists=[x for n in range(1,L+1) for x in itertools.product(vals,repeat=n)]
    with Pool(4) as p:
        for x,r in p.imap_unordered(job,lists,chunksize=64):
            C[r]+=1
            if r!='list': bad.append((x,r))
    print(len(lists),C); print(bad[:30])
