import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from localrun import lrun
from phig import blocks
def le(tl,W=4,fuel=10**8):
    X=[1,1]+tail_cells(tl)
    r=X+[0]*(3*len(X)+64)
    return lrun(fuel,[1,0]*W,r,1)
if __name__=="__main__":
    rnd=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    for L in [5,10,20,40,80,160]:
        worst=0; outs={}
        for it in range(int(sys.argv[1])):
            j=rnd.randint(0,3)
            tl=[1]*j+[2]+[rnd.choice([0,1,2,1,2,3,4,5,6]) for _ in range(L)]
            while tl[-1]==0: tl.pop()
            res=le(tl)
            if res is None: print('FUEL',tl); continue
            k=res[0]+(str(res[3]) if res[0]!='halt' else '')
            outs[k]=outs.get(k,0)+1
            if res[0]!='halt' and (res[0]!='exL' or res[3]!=2): print('ODD',res[0],res[3],tl)
            if res[1]>worst: worst=res[1]; wt=tl
        print(L,outs,worst,wt[:30])
