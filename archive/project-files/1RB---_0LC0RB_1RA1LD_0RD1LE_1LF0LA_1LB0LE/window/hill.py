import sys, random; sys.argv_=sys.argv; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
random.seed(int(sys.argv_[1])); L=int(sys.argv_[2]); iters=int(sys.argv_[3])
def score(Y):
    f=flush(Y,100000); return f if f is not None else 10**9
best=''.join(random.choice('aaabD') for _ in range(L)); bs=score(best)
for it in range(iters):
    Y=list(best)
    for _ in range(random.randint(1,4)):
        op=random.random(); k=random.randrange(len(Y)) if Y else 0
        if op<0.6 and Y: Y[k]=random.choice('abD')
        elif op<0.8: Y.insert(k,random.choice('abD'))
        elif Y: Y.pop(k)
    Y=''.join(Y)[:L]; s=score(Y)
    if s>=bs:
        if s>bs: print(it,s,Y); sys.stdout.flush()
        best,bs=Y,s
print('best',bs,best)
