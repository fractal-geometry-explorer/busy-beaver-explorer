import sys,random; SAVE=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/istar2.py').read())
Pt=[{'0110':'a','0010':'b','1100':'D'}[P[i:i+4]] for i in range(0,160,4)]
def Sof(ts):
    w=0; s=0
    for t in ts: s+=2.0**w; w+= -1 if t=='D' else 1
    return s
def okf(F):
    w=-8
    for t in F:
        w+= -1 if t=='D' else 1
        if w>1: return False
    return w==0
I=SAVE[4] if len(SAVE)>4 else 'baabbbbbbbbbbabbb'
def score(F):
    if not okf(F) or Sof(Pt+F)>9: return -1
    try: new=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I)))
    except Halt: return 99
    if None in new: return 98
    if any(t=='D' for t in new[-17:]): return 97
    return Sof(new[:-17])
random.seed(int(SAVE[1])); L=int(SAVE[2]); iters=int(SAVE[3])
best=list('D'*20+'a'*28); 
while not okf(best): best.append('a')
bs=score(best); print('start',bs,flush=True)
for it in range(iters):
    F=best[:]
    for _ in range(random.randint(1,3)):
        k=random.randrange(len(F)); op=random.random()
        if op<0.5: F[k]=random.choice('abD')
        elif op<0.75:
            F.insert(k,'D'); F.insert(random.randrange(len(F)),random.choice('ab'))
        elif len(F)>10:
            F.pop(k)
    if len(F)>L: continue
    s=score(F)
    if s>=bs:
        if s>bs: print(it,'%.4f'%s,''.join(F),flush=True)
        best,bs=F,s
print('best',bs,''.join(best))
