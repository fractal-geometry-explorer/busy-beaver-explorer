import sys
from call import T
S='ABCDEF'
def pstep(W, verbose=True, maxt=10**6):
    G=8; tp=[0]*G+[0,0,0,1]+list(W)+[0]*40; off=G+4; pos=off; st=1; t=0
    log=[]
    while t<maxt:
        r=T[(st,tp[pos])]
        if r is None: return 'HALT'
        old=pos; tp[pos]=r[0]; pos+=r[1]; st=r[2]; t+=1
        if old==off and pos==off-1: log.append('<'+S[st])
        if old==off-1 and pos==off: log.append('>'+S[st])
        if pos<=G+0 or (st==5 and tp[pos]==1 and tp[pos+1]==1 and tp[pos+2]==1 and tp[pos+3]==0 and pos==G+1):
            break
    return log, ''.join(map(str,tp[G:G+4])), ''.join(map(str,tp[off:off+20])), t, S[st], pos-G
for s in sys.argv[1:]:
    print(s, pstep([int(c) for c in s]))
