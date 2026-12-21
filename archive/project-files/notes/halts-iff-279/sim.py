import sys
M="1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC"
T={}
for i,tr in enumerate(M.split('_')):
    s="ABCDEF"[i]
    for b in (0,1):
        t=tr[3*b:3*b+3]
        T[(s,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
def tape_from_runs(runs):
    # left end: head at cell 0 in D, tape: 0 then runs separated by single 0
    cells=[0]
    for i,r in enumerate(runs):
        cells+= [1]*r
        cells.append(0)
    return cells
def runs_of(cells, lo):
    s=''.join(map(str,cells[lo:])).rstrip('0')
    # strip leading single 0 (the head cell)
    return [len(x) for x in s[1:].split('0')] if s else []
def visit(runs, maxsteps=10**7, trace=False):
    tape=dict(enumerate(tape_from_runs(runs)))
    pos=0; st='D'; lo=0; steps=0; ev=[]
    while steps<maxsteps:
        b=tape.get(pos,0)
        t=T[(st,b)]
        if t is None: return None, steps, ev
        w,d,ns=t; tape[pos]=w; pos+=d; st=ns; steps+=1
        if trace: ev.append((st,pos))
        if pos<lo:
            lo=pos
            if st=='D':
                hi=max(k for k,v in tape.items() if v) if any(tape.values()) else pos
                cells=[tape.get(i,0) for i in range(lo,hi+1)]
                return runs_of(cells,0), steps, ev
    return 'limit',steps,ev
if __name__=="__main__":
    r=list(map(int,sys.argv[1:]))
    for _ in range(40):
        r2,s,_=visit(r)
        print(s, r2); r=r2
        if r2 is None: break
