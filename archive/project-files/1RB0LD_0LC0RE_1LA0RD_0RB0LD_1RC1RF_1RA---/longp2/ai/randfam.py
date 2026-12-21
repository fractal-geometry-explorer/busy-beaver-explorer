import sys,random,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/transient')
exec(open('/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/transient/cascade_auto.py').read().split("if __name__ == '__main__':")[0])
T2=T
def call(tape,pos0,c):
    """head steps onto cell pos0 (the chain's front cell) in state c; run until it steps right of pos0. tape: dict"""
    p=pos0; s=c; n=0
    while p<=pos0:
        tr=T2[(s,tape.get(p,0))]
        if tr is None: return 'HALT',n
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; n+=1
        if n>10**7: return 'LONG',n
    return s,n
def plus_q0(tape,pos0):
    """one Q0 '+1' from the front: D (expect B), then C (E, or B then C->E). returns list of exchanges"""
    ex=[]
    a,_=call(tape,pos0,'D'); ex.append(('D',a))
    if a!='B': return ex,False
    a,_=call(tape,pos0,'C'); ex.append(('C',a))
    if a=='E': return ex,True
    if a=='B':
        a,_=call(tape,pos0,'C'); ex.append(('C',a))
        return ex,a=='E'
    return ex,False
random.seed(int(sys.argv[1]))
res=collections.Counter(); kinds=collections.Counter()
for trial in range(int(sys.argv[2])):
    # build family chain far end first: '10' then t0 ones-run (>=2) then random t0/t1
    k=random.randint(2,12)
    words=['10']+['1010']*k
    for _ in range(random.randint(0,12)):
        words.append(random.choice(['1000','1010','110','110']))
    cells=''.join(words)
    n=len(cells); tape={i-n:int(ch) for i,ch in enumerate(cells) if ch=='1'}   # front cell at -1
    pos0=-1
    # +1s until one is abnormal (the overflow)
    for it in range(100000):
        lo_before=min(tape) if tape else 0
        ex,ok=plus_q0(tape,pos0)
        if not ok: break
    else: res['no overflow']+=1; continue
    # after the overflowing +1's last exchange, parse the tape from far end to front
    lo=min(tape)
    post=''.join(str(tape.get(i,0)) for i in range(lo,pos0+1))
    rd=tparse(post)
    fronts=sorted(set(PN[ROWS[r[-1]][1]] for r in rd)) if rd else []
    res['parses' if rd else 'no parse']+=1
    kinds[(tuple(ex),tuple(fronts))]+=1
print(res)
for k,v in kinds.most_common(): print(v,k)
