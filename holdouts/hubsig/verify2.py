import sys, os, collections, difflib
from verify import seq
N=int(os.environ.get('N',4000))
def run(a,b):
    A,B=seq(a)[:N],seq(b)[:N]
    out=[]
    for flip in (0,1):
        sa=[(s^flip,d) for s,d in A]; sb=B
        # exact
        sm=difflib.SequenceMatcher(None,sa,sb,autojunk=False); ex=sum(x.size for x in sm.get_matching_blocks())
        # side-only coarse
        sm2=difflib.SequenceMatcher(None,[s for s,d in sa],[s for s,d in sb],autojunk=False)
        pairs=[]
        for blk in sm2.get_matching_blocks():
            for t in range(blk.size): pairs.append((sa[blk.a+t][1],sb[blk.b+t][1]))
        # affine fit from pairs
        cnt=collections.Counter()
        for (x1,y1),(x2,y2) in zip(pairs,pairs[1:]):
            if x1!=x2 and (y2-y1)*(1)!=0:
                from fractions import Fraction as F
                r=F(y2-y1,x2-x1); cnt[(r,y1-r*x1)]+=1
        aff=None
        if cnt:
            (r,c),_=cnt.most_common(1)[0]; aff=(str(r),str(c),round(sum(1 for x,y in pairs if y==r*x+c)/max(1,len(pairs)),3))
        out.append(dict(flip=flip,exact=round(2*ex/(len(sa)+len(sb)),3),affine=aff,nA=len(A),nB=len(B)))
    return max(out,key=lambda o:(o['exact'],o['affine'][2] if o['affine'] else 0))
if __name__=='__main__':
    print(run(sys.argv[1],sys.argv[2]))
