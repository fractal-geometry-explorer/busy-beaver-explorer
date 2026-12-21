import sys, random; ARGS=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
from epochmap import epoch_map
I='baabbbbbbbbbbabbb'
def ok(F):
    w=-8
    for t in F:
        w+= -1 if t=='D' else 1
        if w>1: return False
    return w==0
def score(F):
    if not ok(F): return -1
    f=flush(F+I,300000); return f if f is not None else 10**9
random.seed(int(ARGS[1])); L=int(ARGS[2]); iters=int(ARGS[3])
best='a'*8+'aD'*(L//2); bs=score(best)
for it in range(iters):
    Y=list(best)
    for _ in range(random.randint(1,4)):
        op=random.random(); k=random.randrange(len(Y))
        if op<0.5: Y[k]=random.choice('abD')
        elif op<0.75: Y.insert(k,random.choice('abD')); Y.insert(random.randrange(len(Y)),random.choice('abD'))
        else: Y.pop(k)
    Y=''.join(Y); s=score(Y)
    if s>=bs:
        if s>bs: print(it,s,Y,flush=True)
        best,bs=Y,s
print('best',bs,best)
