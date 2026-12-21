import sys, itertools, collections
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/py')
from listmap import tm_next
from multiprocessing import Pool
L=int(sys.argv[1]); vals=eval(sys.argv[2])
def m1(x): return sum((r-4)//2 for r in x if r>=6)
def job(x):
    z=tm_next(list(x),10**7)
    return x, (z if isinstance(z,str) else 'list')
if __name__=='__main__':
    best={}
    lists=[x for n in range(1,L+1) for x in itertools.product(vals,repeat=n)]
    with Pool(4) as p:
        for x,r in p.imap_unordered(job,lists,chunksize=64):
            if r=='HALT':
                k=m1(x)
                if k not in best or len(x)<len(best[k]): best[k]=x
    for k in sorted(best)[:8]: print('minus-one timers',k,'example',best[k])
