import pickle,sys
from inv10 import *
from fastabs import fstep
def levels(it):
    """split items into (prefix-nondigits, levels) where each level starts at a d0(0,v)/d1(1,v) digit"""
    lv=[]; cur=None; pre=[]
    for x in it:
        if isinstance(x,tuple) and len(x)==3 and ((x[0]==0 and x[1]==0) or (x[0]==1 and x[1]==1)):
            cur=[x]; lv.append(cur)
        elif isinstance(x,tuple) and len(x)==3 and cur is not None: cur.append(x)
        else: cur=None; lv.append(x)
    return lv
def report(seg):
    ds=seg[::-1]; out=[]
    for i,d in enumerate(ds):
        t=ds[i+1:]; r=Rof(t); p=len(t)
        out.append('%s%s%s'%('A' if PA(d,r,p) else '-','0' if PB(0,d,r,p) else '-','1' if PB(1,d,r,p) else '-'))
    return ' '.join(out[::-1])
if __name__=='__main__':
    it,a,b=pickle.load(open(sys.argv[1],'rb'))
    for s in range(int(sys.argv[2])):
        lv=levels(it)
        print(s,' | '.join((x if isinstance(x,str) else ('Y' if isinstance(x,tuple) and x[0]=='Y' else ('L%d:'%len(x)+report(x)[:120] if isinstance(x,list) else '?'))) for x in lv[:8]))
        it,a,b,r,k=fstep(it,a,b)
