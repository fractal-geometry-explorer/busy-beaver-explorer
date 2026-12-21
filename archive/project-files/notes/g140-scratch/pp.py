import sys,random
sys.path.insert(0,'/tmp/g140');sys.path.insert(0,'/tmp/g140/d')
src=open('/tmp/g140/fastsim2.py').read()
src=src.replace("else: events.append(('P-no-z',stack[-1][0] if stack else None))",
 "else:\n                    events.append(('P-no-z',stack[-1][0] if stack else None)); INFO.append(dict(p=p,r=r,R=R,stack=[list(x) for x in stack],out=[list(o) for o in out]))")
ns={'INFO':[]};exec(compile(src,'f','exec'),ns)
from dtest import run
random.seed(int(sys.argv[1]));n=0
while n<int(sys.argv[2]):
    ds=[1]+[random.randint(2,8) for _ in range(random.randint(1,5))]+[1]
    ns['INFO'].clear()
    try: r,ph,ev=ns['reset_runs']([[d,1] for d in ds[1:-1]])
    except Exception: continue
    if not ns['INFO']: continue
    n+=1
    print(ds,'model',r,'direct',run(ds)); print('   first P-on-P:',ns['INFO'][0])
