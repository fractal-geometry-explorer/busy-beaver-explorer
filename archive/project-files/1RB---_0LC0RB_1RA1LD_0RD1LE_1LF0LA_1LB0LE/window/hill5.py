import sys, random; ARGS=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
random.seed(int(ARGS[1])); L=int(ARGS[2]); iters=int(ARGS[3]); WMAX=int(ARGS[4])
Pt=[{'0110':'a','0010':'b','1100':'D'}[P[i:i+4]] for i in range(0,160,4)]
def maxw(Y):
    w=0; mx=-99
    for t in Pt+list(Y)[:-1]:
        w+= -1 if t=='D' else 1; mx=max(mx,w)
    return mx
def fin(Y):
    w=0
    for t in Pt+list(Y): w+= -1 if t=='D' else 1
    return w
def score(Y):
    if maxw(Y)>WMAX or fin(Y)!=WMAX+1: return -1
    f=flush(Y,400000); return f if f is not None else 10**9
best=ARGS[5] if len(ARGS)>5 else ''.join(random.choice('abDD') for _ in range(L))

bs=score(best)
for it in range(iters):
    Y=list(best)
    for _ in range(random.randint(1,4)):
        op=random.random(); k=random.randrange(len(Y)) if Y else 0
        if op<0.6 and Y: Y[k]=random.choice('abD')
        elif op<0.8: Y.insert(k,random.choice('abD'))
        elif Y: Y.pop(k)
    Y=''.join(Y)[:L]; s=score(Y)
    if s>=bs:
        if s>bs: print(it,s,maxw(Y),Y); sys.stdout.flush()
        best,bs=Y,s
print('best',bs,best)
