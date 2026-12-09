# run machine on a finite window: tape list, head index, state; stop when head leaves window
T={'A':[(1,1,'B'),(0,1,'C')],'B':[(1,1,'C'),(1,1,'A')],'C':[(1,-1,'D'),(0,1,'A')],
   'D':[(0,-1,'E'),(1,1,'A')],'E':[None,(1,-1,'F')],'F':[(1,1,'B'),(0,-1,'F')]}
def runwin(tape,p,s,maxs=10**6):
    tape=list(tape); n=0
    while 0<=p<len(tape) and n<maxs:
        tr=T[s][tape[p]]
        if tr is None: return tape,p,'HALT',n
        w,d,s2=tr; tape[p]=w; p+=d; s=s2; n+=1
    return tape,p,s,n
def S(x): return [int(c) for c in x]
def show(t): return ''.join(map(str,t))
if __name__=='__main__':
    import sys
    w=sys.argv[1]; st=sys.argv[2]; side=sys.argv[3] if len(sys.argv)>3 else 'L'
    t=S(w); p=0 if side=='L' else len(t)-1
    t2,p2,s2,n=runwin(t,p,st)
    print(show(t2),p2,s2,n)
