import random,sys,collections,time
from absrle import oracle, fmtI, toks
from tparse import parse_tokens
random.seed(int(sys.argv[1])); t0=time.time(); c=collections.Counter(); ex=[]
def rd(): 
    r=random.random()
    if r<0.08: return 'M'
    if r<0.14: return ('Y',random.randint(1,4))
    return (random.randint(0,1),random.randint(0,4),random.randint(0,4))
while time.time()-t0<float(sys.argv[2]):
    it=[rd() for _ in range(random.randint(1,6))]; a,b=random.randint(1,4),random.randint(1,4)
    st=(it,a,b); hist=[fmtI(*st)]
    for s in range(12):
        r=oracle(*st)
        if r=='HALT': c['halt@%d'%s]+=1; ex.append(hist[-3:]); break
        p=parse_tokens(r)
        if p is None: c['noparse']+=1; break
        st=p; hist.append(fmtI(*p))
    else: c['alive']+=1
print(c)
for e in ex[:12]: print(' -> '.join(e))
