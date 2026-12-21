M="1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
T={}
for i,s in enumerate(M.split('_')):
    for b in (0,1):
        t=s[3*b:3*b+3]
        T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def cells(w): return [c for x in w for c in ((1,1,1) if x=='1' else (1,1,0))]
def sweep(w, tail=(), maxsteps=10**7):
    """F>0 at pos 0, word cells from pos 1. Run until F at leftmost visited cell (after leaving). Return (status, newword, steps, maxpos)"""
    tape={}
    for i,c in enumerate(list(cells(w))+list(tail)): tape[i+1]=c
    h=0;st=5;lo=0;n=0;mx=0
    while n<maxsteps:
        if n>0 and st==5 and h==lo: break
        b=tape.get(h,0); tr=T[(st,b)]
        if tr is None: return ('halt',None,n,mx)
        wv,d,ns=tr; tape[h]=wv; h+=d; st=ns; n+=1; lo=min(lo,h); mx=max(mx,h)
    else: return ('timeout',None,n,mx)
    hi=max(tape)
    seq=[tape.get(p,0) for p in range(lo+1,hi+1)]
    if tape.get(lo,0)!=0: return ('headcell1',seq,n,mx)
    out=''
    L=len(cells(w))+len(tail)
    seq=seq[:len(seq)]
    # decode into units
    i=0
    while i+3<=len(seq):
        u=tuple(seq[i:i+3])
        if u==(1,1,1): out+='1'
        elif u==(1,1,0): out+='0'
        else: return ('badunit',seq,n,mx)
        i+=3
    return ('ok',out,n,mx)
if __name__=='__main__':
    import sys
    w=sys.argv[1]
    for k in range(int(sys.argv[2])):
        r=sweep(w); print(r[0],r[2],r[1]); 
        if r[0]!='ok': break
        w=r[1]
