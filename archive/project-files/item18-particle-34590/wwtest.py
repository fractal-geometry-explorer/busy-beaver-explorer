import random,collections
from psim import bounce
random.seed(7); R=collections.Counter(); ex={}
for t in range(3000):
    act=['0']
    for i in range(random.randint(1,5)): act+=[random.randint(6,40),'0']
    act=act[:-1]
    w1=random.choice(['00','01']); g=random.randint(1,6); w2=random.choice(['00','01'])
    tail=[]
    for i in range(random.randint(0,4)): tail+=[random.choice(['0','0','00','01']),random.randint(3,30)]
    toks=act+[w1,g,w2,random.randint(3,30)]+tail
    met=None
    for b in range(40):
        out,_,_=bounce(toks)
        if out=='HALT': R[(w2,'halt',met)]+=1; break
        if met is None:
            for x in out:
                if isinstance(x,str) and len(x)>=4: met=x
        toks=out
    else: R[(w2,'ok',met)]+=1
for k,v in sorted(R.items(),key=str): print(k,v)
random.seed(7); shown=collections.Counter()
for t in range(3000):
    act=['0']
    for i in range(random.randint(1,5)): act+=[random.randint(6,40),'0']
    act=act[:-1]
    w1=random.choice(['00','01']); g=random.randint(1,6); w2=random.choice(['00','01'])
    tail=[]
    for i in range(random.randint(0,4)): tail+=[random.choice(['0','0','00','01']),random.randint(3,30)]
    toks=act+[w1,g,w2,random.randint(3,30)]+tail; start=list(toks)
    met=None; hist=[]
    for b in range(40):
        out,_,_=bounce(toks)
        if out=='HALT': res='halt'; break
        if met is None:
            for x in out:
                if isinstance(x,str) and len(x)>=4: met=x
        hist.append(out); toks=out
    else: res='ok'
    key=(w2,res,met)
    if key in [('00','halt','0000'),('01','ok','0001')] and shown[key]<2:
        shown[key]+=1; print('==',key,start)
        for h in hist[-4:]: print('   ',h[:16])
