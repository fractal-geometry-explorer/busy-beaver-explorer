from sim import T
def runseg(w, s, pos, maxsteps=100000):
    """w list of bits; head at pos in state s. run until head leaves [0,len). return (side, state, w, steps)"""
    w=list(w); h=pos; n=0
    while 0<=h<len(w):
        tr=T[(s,w[h])]
        if tr is None: return ('HALT',s,w,n)
        a,d,s2=tr; w[h]=a; h+=d; s=s2; n+=1
        if n>maxsteps: return ('LOOP',s,w,n)
    return ('R' if h>=len(w) else 'L', s, w, n)
S='ABCDEF'
def bits(x): return [int(c) for c in x]
def st(w): return ''.join(map(str,w))
if __name__=='__main__':
    for k in range(1,9):
        tok='01'*k+'0'
        for s in range(6):
            r=runseg(bits(tok),s,0)
            print(k,S[s],'->',r[0],S[r[1]],st(r[2]),r[3])
