from sweep import T
def runcells(right, state, steps, left=()):
    """tape: left cells (nearest first) at positions -1,-2..; right cells at 0,1,..; run 'steps' steps; return final tape window, head pos, state; error if reads outside"""
    tape={}
    for i,c in enumerate(right): tape[i]=c
    for i,c in enumerate(left): tape[-1-i]=c
    h=0; st=state
    for _ in range(steps):
        if h not in tape: raise Exception('read outside at %d'%h)
        tr=T[(st,tape[h])]
        if tr is None: raise Exception('halt')
        w,d,ns=tr; tape[h]=w; h+=d; st=ns
    return tape,h,st
S={'P':[1,1,1],'Q':[1,1,0]}
def U(s): return [c for x in s for c in S[x]]
def mid(lam, steps):
    right=[1,1,1,0]+U(lam)
    tape,h,st=runcells(right,2,steps)
    assert h==0 and st==5 and tape[0]==1, (h,st)
    out=[tape[i] for i in range(1,len(right))]
    return out
for name,lam,m in (('S0','QQ',16),('S1','PPQ',36),('S2','QP',16)):
    out=mid(lam,m); print(name,lam,'->',''.join(map(str,out)), 'units?', len(out)%3)
# S3 pieces
right=[1,1,1,0]+U('PPP')+[1]
tape,h,st=runcells(right,2,26); print('3a',h,"ABCDEF"[st], 'M(nearest first)=',[tape[h-1-i] for i in range(h)])
tape,h,st=runcells([1,1,1,1,0],2,16,left=[0,1]); print('3c',h,"ABCDEF"[st],tape[h],'out3=',[tape[i] for i in range(h+1,5)])
M=[tape2 for tape2 in []]
Mp=[0,1,0,1,0,1,0,1,0,0,0,1]
tape,h,st=runcells([1],5,14,left=Mp); print('3e',h,"ABCDEF"[st],tape[h],'out4=',[tape[i] for i in range(h+1,1)])
