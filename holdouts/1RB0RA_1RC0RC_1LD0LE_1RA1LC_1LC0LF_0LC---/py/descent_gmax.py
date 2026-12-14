import sys, random
sys.path.insert(0,'.')
from qweight import nxt
import descent
from multiprocessing import Pool
def gvals(u):
    # g of each maximal balanced subword starting after a V (subtree contents) -- compute g of every subtree V w X
    st=[[]]; mx=0
    for c in u:
        if c=='V': st.append([])
        else:
            if len(st)==1: return mx
            inner=st.pop(); gw=sum(inner)
            g = (gw+1)//2 if c=='K' else gw//2+1
            st[-1].append(g); mx=max(mx,gw,g)
    return max([mx]+[sum(s) for s in st])
def f(w):
    out=[];u=w
    for d in range(6):
        if d>=1: out.append((d,gvals(u),len(u)))
        u=nxt(u)
        if u is None: break
    return out
if __name__=="__main__":
    descent.L=int(sys.argv[1]); ws=[]; descent.gen('',0,ws)
    mx={}
    with Pool() as p:
        for o in p.imap_unordered(f,ws,chunksize=2000):
            for d,g,l in o: mx[d]=max(mx.get(d,(0,0)),(g,l))
    print(mx)
    u='VKQ'
    for r in range(30):
        u=nxt(u)
        if r%5==4: print("run round",r+1,"max g",gvals(u),"len",len(u))
    random.seed(1)
    for t in range(5):
        u=''.join(random.choice(['VQ','VK','VVKQ']) for _ in range(40))
        for d in range(4): u=nxt(u)
        print("random 80-token start, 4 rounds: max g",gvals(u),"len",len(u))
