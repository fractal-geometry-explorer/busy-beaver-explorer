"""Region call explorer for the right side. A region = word w at cells 0..len-1; the head enters at cell 0 from the left
(cell -1) in state s. When the head steps to cell len it makes a call to the region on the right; the oracle answers with a
return state (the head comes back onto cell len-1). When it steps to cell -1 the call returns."""
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
def run(w, s, oracle, maxsteps=10000):
    """oracle(k, entry_state) -> return state for the k-th call to the right. Returns (final word, return state, calls list)"""
    tape=list(map(int,w)); p=0; calls=[]; n=len(tape); steps=0
    while True:
        if p==n:
            r=oracle(len(calls), s); calls.append((s,r)); s=r; p=n-1; continue
        if p<0: return ''.join(map(str,tape)), s, calls
        tr=T[(s,tape[p])]
        if tr is None: return None,'HALT',calls
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]; steps+=1
        if steps>maxsteps: return None,'LOOP',calls
def explore(w, s, answers=('A','D'), depth=4):
    """all outcomes over every sequence of right answers (up to depth calls)"""
    res=[]
    def rec(seq):
        def orc(k, e):
            if k<len(seq): return seq[k]
            raise IndexError
        try:
            out=run(w,s,orc)
            res.append((tuple(seq),out))
        except IndexError:
            if len(seq)>=depth: res.append((tuple(seq),('...',))); return
            for a in answers: rec(seq+[a])
    rec([])
    return res
if __name__=='__main__':
    for w in ['100','010','110','1010']:
        for s in 'C':
            for seq,out in explore(w,s):
                print(w,s,'right answers',seq,'->',out)
