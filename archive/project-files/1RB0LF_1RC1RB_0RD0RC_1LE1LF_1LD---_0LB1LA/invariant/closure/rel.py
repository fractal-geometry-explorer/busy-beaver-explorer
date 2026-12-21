"""One-sweep relation of 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA on counter words (within a phase, K large).
Right side (block 1^K0, zeros 0^Z0, blank) simulated concretely; counter word w handled by crossing sequences."""
M="1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA".split('_')
TB={}
for s in range(6):
    for b in range(2):
        x=M[s][3*b:3*b+3]
        TB[s,b]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
LMAX=12

def right_side(K0,Z0):
    """Enumerate crossing sequences at the boundary left of the block. Returns list of (cs, cells_after, ok).
    cs: tuple of ('L',state) / ('R',state) alternating, starting with L (head leaves to the left)."""
    out=[]
    def go(tape,p,s,hi,cs):
        # run concretely until head leaves left (p<0), halts, or sweep ends
        steps=0
        while True:
            if p<0:
                if len(cs)+2>LMAX: return
                for g in range(6):
                    go(list(tape),0,g,hi,cs+(('L',s),('R',g)))
                return
            r=tape[p]
            if steps>0 or cs:
                if s==2 and r==0 and p>=hi:
                    out.append((cs,tuple(tape))); return
            e=TB[s,r]
            if e is None: return   # halt inside block region: not consistent with no-halt
            tape[p]=e[0]; p+=e[1]; s=e[2]; steps+=1
            if p>hi: hi=p
            if p>=len(tape)-1: tape.append(0)
            if steps>10**6: return
    tape=[1]*K0+[0]*Z0+[0]*16
    p=K0+Z0-1
    # first step special: i>0 condition in engine; we pass steps=0 and cs=() so the start is not taken as end
    go(tape,p,2,p,())
    return out

def cell_tiles(a, rcs):
    """All (new symbol, left cs, halted?) for a cell with old symbol a and right crossing sequence rcs
    (alternating ('L',X) head enters cell from right in state X, ('R',y) head leaves to the right in y)."""
    res=[]
    def go(sym,s,i,lcs):
        # head is in the cell in state s; i = index of next expected event in rcs (an 'R' exit)
        steps=0
        while True:
            e=TB[s,sym]
            if e is None:
                res.append((None,None,True)); return
            sym=e[0]; d=e[1]; ns=e[2]
            if d==1:
                if i>=len(rcs) or rcs[i]!=('R',ns): return
                i+=1
                if i==len(rcs):
                    res.append((sym,lcs,False)); return
                # next event: head enters from right
                s=rcs[i][1]; i+=1
            else:
                if len(lcs)+2>LMAX: return
                for g in range(6):
                    go(sym,g,i,lcs+(('L',ns),('R',g)))
                return
    if not rcs:
        return [(a,(),False)]
    go(a,rcs[0][1],1,())
    return res
