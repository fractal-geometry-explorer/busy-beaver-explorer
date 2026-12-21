import sys, random
exec(open('validate.py').read().split("from collections import Counter")[0].replace("rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])","rng=random.Random(5); N=0"))
rng=random.Random(7)
T3=[1,1,1,0]+[1]*7
for k in range(0,9):
    res=[]
    for t in range(6):
        kk=rng.randint(2,6); ws=[rng.choice([(3,2),(2,2),(3,3),(2,3)]) for _ in range(kk)]
        d0=(2,2)
        pre=T3+[0]*k
        try: m=event(ws,d0,pre); mres=('done',m[1],m[2])
        except Flag as e: mres=('FLAG',str(e.args[0])[:60])
        t_=tm_event(ws,d0,pre,False)
        res.append((mres==t_, mres[0], t_[0]))
    print(k,res)
