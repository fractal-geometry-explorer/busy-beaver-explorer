"""Left-region explorer: a word w (nearest the caller first) in front of an abstract region L answering protocol QL.
Simulate one protocol-P call into w from the right, over all answers L may give; report what w answers and how many
unit calls of QL it passes to L."""
import itertools
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
class LReg:
    """abstract left region with protocol q; tracks phase; answers via a choice iterator"""
    def __init__(s,q,choices): s.q=q; s.ph=0; s.units=0; s.ch=choices; s.bad=None
    def call(s,st):
        q=s.q
        if q==0:
            if s.ph==0:
                if st!='D': s.bad='Q0 expects D got %s'%st; return None
                s.ph=1; return 'B'
            if s.ph in (1,2):
                if st!='C': s.bad='Q0 expects C got %s'%st; return None
                if s.ph==2: s.ph=0; s.units+=1; return 'E'
                r=next(s.ch)
                if r=='E': s.ph=0; s.units+=1; return 'E'
                s.ph=2; return 'B'
        if q==1:
            if s.ph==0:
                if st!='A': s.bad='Q1 expects A got %s'%st; return None
                r=next(s.ch)
                if r=='B': s.units+=1; return 'B'
                s.ph=1; return 'D'
            exp={1:('D','B'),2:('C','D'),3:('A','B')}[s.ph]
            if st!=exp[0]: s.bad='Q1 group expects %s got %s'%(exp[0],st); return None
            s.ph=(s.ph+1)%4
            if s.ph==0: s.units+=1
            return exp[1]
        if q==2:
            if st not in 'AD': s.bad='Q2 expects A/D got %s'%st; return None
            s.units+=1; return 'C'
def call(w, st, L, maxsteps=5000):
    """head enters w[0] in st from the right. returns (exit state, new word) when it leaves w to the right."""
    w=list(w); p=0; k=0
    while True:
        if p<0: return st, w
        if p>=len(w):
            r=L.call(st)
            if r is None: return 'BAD:'+L.bad, w
            st=r; p=len(w)-1; continue
        tr=T[(st,w[p])]
        if tr is None: return 'HALT', w
        w[p]=tr[0]; p+= -tr[1]  # nearest-first indexing: moving Left = deeper = p+1
        # careful: tr[1]=+1 means move right (toward caller) -> p-1 ; -1 means left -> p+1
        st=tr[2]; k+=1
        if k>maxsteps: return 'LOOP', w
def proto_call(w, P, L):
    """one unit call of protocol P into w; returns (ok, w', answer-sequence) or (False, reason)"""
    seq=[]
    if P==0:
        a,w2=call(w,'D',L); seq.append('D'+a)
        if a!='B' or w2!=list(w): return False, seq
        a,w3=call(w,'C',L); seq.append('C'+a)
        if a=='E': return True, w3, seq
        if a=='B':
            a2,w4=call(w3,'C',L); seq.append('C'+a2)
            if a2=='E': return True, w4, seq
        return False, seq
    if P==1:
        a,w2=call(w,'A',L); seq.append('A'+a)
        if a=='B': return True, w2, seq
        if a=='D':
            b,w3=call(w2,'D',L); seq.append('D'+b)
            if b!='B' or w3!=w2: return False, seq
            c,w4=call(w2,'C',L); seq.append('C'+c)
            if c!='D': return False, seq
            d,w5=call(w4,'A',L); seq.append('A'+d)
            if d=='B': return True, w5, seq
        return False, seq
    if P==2:
        a,w2=call(w,'A',L); seq.append('A'+a)
        # Q2 requires both an A-call and a D-call to give C with the same result; test A path
        if a=='C': return True, w2, seq
        return False, seq
def explore(w, P, QL, n=1, maxbranch=6):
    """all branches of n unit calls; returns set of (final word, units passed) or failures"""
    res=set()
    for choices in itertools.product('EB' if QL==0 else ('BD' if QL==1 else 'C'), repeat=maxbranch):
        L=LReg(QL, iter(list(choices)+['E']*20))
        cur=list(w); ok=True; seqs=[]
        for i in range(n):
            r=proto_call(cur,P,L)
            if not r[0]: res.add(('FAIL',tuple(r[1]),L.bad)); ok=False; break
            cur=r[1]; seqs.append(tuple(r[2]))
        if ok: res.add((''.join(map(str,cur)), L.units))
    return res
if __name__=='__main__':
    import sys
    # sanity: d0 digit 1000 (left-to-right) = nearest-first 0001 ; P=0, QL=0
    print('d0f', explore([0,0,0,1],0,0))
    print('d0t', explore([0,1,0,1],0,0))
    print('m  ', explore([0,1,1,0],0,1))
