from tm import T
def blocks_to_cells(bl):
    c=[]
    for m in bl: c+=[1]*(4*m+1)+[0]
    return c
def cells_to_blocks(c):
    s=''.join(map(str,c)).rstrip('0')
    out=[]
    for part in s.split('0'):
        n=len(part)
        out.append((n-1)/4 if (n-1)%4 else (n-1)//4)
    return out
def tick(W0cell,Wcells,state=0,maxsteps=10**7):
    # tape: index 0 = W[0] cell; head at 0 in state; run until head < 0
    tape=dict(enumerate([W0cell]+Wcells));h=0;s=state;n=0
    while h>=0:
        r=tape.get(h,0)
        if (s,r) not in T: return ('HALT',n,h,tape)
        w,d,ns=T[(s,r)];tape[h]=w;h+=d;s=ns;n+=1
        if n>maxsteps: return ('LONG',n,h,tape)
    L=max(tape)+1
    return ("ABCDEF"[s],n,[tape.get(i,0) for i in range(L)])
if __name__=="__main__":
    import sys
    bl=[int(x) for x in sys.argv[1].split(',')]
    c=blocks_to_cells(bl)
    for i in range(int(sys.argv[2])):
        r=tick(1,c)
        if r[0] in('HALT','LONG'): print(r[:3]);break
        st,n,cells=r
        c=cells[1:]
        print(st,n,cells[0],cells_to_blocks(c))
