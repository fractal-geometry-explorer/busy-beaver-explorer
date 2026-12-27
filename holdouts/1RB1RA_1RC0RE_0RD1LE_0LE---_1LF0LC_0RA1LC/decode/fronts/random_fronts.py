import sys,random
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'py')); import stack
rnd=random.Random(int(sys.argv[1])); T=int(sys.argv[2]); P=int(sys.argv[3]); FR=sys.argv[4].split(',')
halts=[]
for t in range(T):
    w=''
    for i in range(rnd.randint(1,5)):
        gap=''.join(rnd.choice(['13','13','13','14']) for _ in range(rnd.choice([0,1,1,2,3,5,8,20])))
        f=rnd.choice(FR)
        if f=='0' and not (gap.endswith('13')): gap+='13'
        w+=gap+f
    w+='13'*rnd.randint(1,10)+'14'*rnd.randint(1,6)+'13'
    c=rnd.choice([1,4]); M=[int(ch) for ch in w]
    for p in range(P):
        r=stack.pass_map(c,M)
        if isinstance(r,str): halts.append((c,w,p)); break
        c,M=r
print('trials',T,'halts',len(halts))
for h in halts[:6]: print(' ',h)
