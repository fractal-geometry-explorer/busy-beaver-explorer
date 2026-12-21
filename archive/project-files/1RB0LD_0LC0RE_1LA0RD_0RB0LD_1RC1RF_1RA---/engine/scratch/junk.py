import sys, re, collections
sys.path.insert(0,'/tmp/w/py')
from cparse import TOK
# WF grammar: state = protocol type expected by the next region to the left (0,1,2)
G = {0: [('d0',0),('m',1)], 1: [('d1',1),('x1',2)], 2: [('d2',2),('x2',2),('p',0)]}
def reach_from(s, i0, st0):
    """s: left part (string, head at right end). From consumed i0 in state st0, return dict consumed->set(states)"""
    n=len(s); R=collections.defaultdict(set); R[i0].add(st0); best=i0
    for i in range(i0, n+1):
        if i not in R: continue
        best=i
        for st in list(R[i]):
            for kind,nx in G[st]:
                for w,b in TOK[kind]:
                    L=len(w)
                    if i+L<=n and s[n-i-L:n-i]==w: R[i+L].add(nx)
    return R, best
out=collections.Counter()
for l in open(sys.argv[1]):
    x=l.split(); lo=int(x[2]); B=int(x[3]); tp=x[6]
    left=tp[:B-lo-1]; n=len(left)
    R,best=reach_from(left,0,0)
    if best>=n-4: continue
    # at the failure: states reachable at 'best' (and slightly before); try skipping w cells
    found=None
    for i in sorted(R, reverse=True)[:6]:
        for st in R[i]:
            for w in range(1,9):
                for st2 in (0,1,2):
                    R2,b2=reach_from(left,i+w,st2)
                    if b2-(i+w) >= 40 or b2>=n-4:
                        found=(i,st,left[n-i-w:n-i],st2,b2); break
                if found: break
            if found: break
        if found: break
    if found:
        i,st,word,st2,b2=found
        out[(st,word,st2)]+=1
        print('e%d dist %d: in-type %d word %s out-type %d; then parses %d more cells (to %d of %d)'%(len(x[1])-1,i,st,word,st2,b2-i-len(word),b2,n))
    else:
        print('e%d no skip found at %d'%(len(x[1])-1,best))
print(out)
