import random,sys,collections,re
from sim import T
def run(cells,h,s,steps):
    tape=dict(enumerate(cells))
    for k in range(steps):
        r=tape.get(h,0)
        t=T[(s,r)]
        if t is None:
            lo=min(tape);hi=max(tape)
            return k,s,h,''.join(str(tape.get(i,0)) for i in range(h-14,h)),''.join(str(tape.get(i,0)) for i in range(h,h+14))
        w,d,s=t; tape[h]=w; h+=d
    return None
random.seed(int(sys.argv[1])); C=collections.Counter(); ex={}
for trial in range(int(sys.argv[2])):
    nb=random.randint(2,9)
    toks=[]
    for i in range(nb):
        toks.append('10'*random.choice([1,1,2,2,3,4,5,8]))
        toks.append(random.choice(['0','0','0','00','01']) if i<nb-1 else '01')
    s='0'+''.join(toks)
    r=run([int(c) for c in s],0,2,200000)
    if r:
        k,st,h,L,R=r
        key=(L[-8:],R[:8])
        C[key]+=1; ex.setdefault(key,s)
for k,v in C.most_common(30): print(v,k[0],'|',k[1],'  ex',ex[k])
