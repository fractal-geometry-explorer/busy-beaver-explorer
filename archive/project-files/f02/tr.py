import sys
from symg import parse
# trace: head at q in state st, left ctx (nearest first) + unknown, stream prefix; print each time head exits prefix on right or goes left of q-D
def trace(tm,st,left,prefix,maxn=500):
    left=list(left)+['x%d'%i for i in range(6)]; right=list(prefix); n=0
    hist=[]
    while True:
        if not right:
            return 'EXIT-R state %s after %d steps, left(nearest first)=%s'%('ABCDEF'[st],n,''.join(map(str,left[:len(prefix)+len(left)-6])))
        c=right[0]
        if isinstance(c,str): return 'READ-UNKNOWN-L state %s n=%d right=%s'%('ABCDEF'[st],n,''.join(map(str,right)))
        t=tm[(st,c)]
        if t is None: return 'HALT n=%d'%n
        w,d,ns=t
        if d=='R': left=[w]+left; right=right[1:]
        else: right=[left[0],w]+right[1:]; left=left[1:]
        st=ns; n+=1
        if n>maxn: return 'LONG'
if __name__=='__main__':
    tm=parse(sys.argv[1]); st=ord(sys.argv[2])-65
    print(trace(tm,st,[int(c) for c in sys.argv[3]] if sys.argv[3]!='-' else [],[int(c) for c in sys.argv[4]]))
