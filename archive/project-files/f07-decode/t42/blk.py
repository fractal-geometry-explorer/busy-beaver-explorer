M="1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
T={}
for i,s in enumerate(M.split('_')):
    for r in range(2):
        c=s[3*r:3*r+3]
        T[('ABCDEF'[i],r)]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,c[2])
def run(tape,p,s,stop,maxs=10**6):
    t=dict(enumerate(tape))
    for n in range(maxs):
        r=t.get(p,0); tr=T[(s,r)]
        if tr is None: return 'HALT',t,p,s,n
        t[p]=tr[0]; p+=tr[1]; s=tr[2]
        if stop(p,s): return 'ok',t,p,s,n
    return 'max',t,p,s,n
def show(t,a,b): return ''.join(str(t.get(i,0)) for i in range(a,b))
# A pass over one block 1^k 00 : tape  [pad 1^7 00] 1^k 00 [10] with A on the '1' of '10'? per lean: A config: left=..00 1^k (reversed), right = 1 0 R, head reads 1
for k in range(1,26):
    pre=[1]*7+[0,0]           # a level-1 block to the left as context
    tape=[0]*5+pre+[1]*k+[0,0]+[1,0]+[1]*7+[0,0]+[0]*10
    p=5+len(pre)+k+2   # head on the '1' of '10'
    st,t,p2,s,n=run(tape,p,'A',lambda p,s: p<5+len(pre)-0 )
    out=show(t,5+len(pre)-1,5+len(pre)+k+4)
    # now C pass: put C right after, on the cell left of block start reading... emulate: C going right from p2
    st2,t2,p3,s3,n2=run([t.get(i,0) for i in range(0,60)],p2,s,lambda p,s: p>5+len(pre)+k+4,10**5)
    print(k, st, s, out, '| then', st2, s3, show(t2,5+len(pre)-1,5+len(pre)+k+4))
