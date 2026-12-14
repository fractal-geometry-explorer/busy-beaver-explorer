"""Letter transducers of T45 in the left-to-right call view.  A call of type q enters word w at its first cell in
state q; it returns when the head crosses back left of w[0] (the return type is the state then).  Crossings into
the rest X are sub-calls; their answer is chosen from RESP (found in the run).  Prints the decision tree."""
import sys
from call import T
S='ABCDEF'
RESP={'B':'EC','E':'FC','A':'F'}
def explore(w, q, answers=(), maxt=10**5):
    tp=list(w); n=len(tp); pos=0; st=S.index(q); subs=[]; ai=0; t=0
    while t<maxt:
        if pos==n:
            s=S[st]
            if ai<len(answers):
                subs.append(s+answers[ai]); st=S.index(answers[ai]); ai+=1; pos=n-1; continue
            return ('need', s, tuple(subs), tuple(tp))
        if pos<0: return ('ret', S[st], tuple(subs), tuple(tp))
        r=T[(st,tp[pos])]
        if r is None: return ('HALT',None,tuple(subs),tuple(tp))
        tp[pos]=r[0]; pos+=r[1]; st=r[2]; t+=1
    return ('loop',None,tuple(subs),tuple(tp))
def tree(w,q,answers=()):
    r=explore(w,q,answers)
    if r[0]=='need':
        s=r[1]
        if s not in RESP: return [('UNKNOWN-subcall',s,answers)]
        out=[]
        for a in RESP[s]: out+=tree(w,q,answers+(a,))
        return out
    return [(r[0],r[1],' '.join(r[2]),''.join(map(str,r[3])))]
if __name__=="__main__":
    for w in sys.argv[1:]:
        for q in 'BEA':
            for leaf in tree([int(c) for c in w],q):
                print(w,q,leaf)
