import itertools,sys
from seg import runseg,S
def rots(w): return [w[i:]+w[:i] for i in range(len(w))]
def find_r(w, maxu=6):
    res=[]
    for wr in rots(w):
        for q in range(6):
            for lu in range(maxu+1):
                for u in itertools.product([0,1],repeat=lu):
                    tape=list(u)+[int(c) for c in wr]
                    side,s2,out,n=runseg(tape,q,lu)
                    if side=='R' and s2==q and tuple(out[len(wr):])==u:
                        res.append((wr,S[q],''.join(map(str,u)),''.join(map(str,out[:len(wr)])),n))
                if any(r[0]==wr and r[1]==S[q] for r in res): break
    return res
def find_l(w, maxu=6):
    # head on last cell of w, moving left; u to the right of w travels; head must leave at left in same state with u restored (u right of w region shifted)
    res=[]
    for wr in rots(w):
        for q in range(6):
            for lu in range(maxu+1):
                for u in itertools.product([0,1],repeat=lu):
                    tape=[int(c) for c in wr]+list(u)
                    side,s2,out,n=runseg(tape,q,len(wr)-1)
                    if side=='L' and s2==q and tuple(out[:lu])==u:
                        res.append((wr,S[q],''.join(map(str,u)),''.join(map(str,out[lu:])),n))
                if any(r[0]==wr and r[1]==S[q] for r in res): break
    return res
if __name__=='__main__':
    w=sys.argv[1]
    for r in find_r(w): print('R',*r)
    for r in find_l(w): print('L',*r)
