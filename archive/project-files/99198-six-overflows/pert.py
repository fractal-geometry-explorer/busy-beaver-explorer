import random, subprocess, sys, collections
rng=random.Random(int(sys.argv[2])); C=collections.Counter()
for it in range(int(sys.argv[1])):
    k=rng.randint(1,5)
    V=[rng.randint(0,3000) for _ in range(k+1)]
    out=subprocess.run(['timeout','20','./cyc']+[str(x) for x in V],capture_output=True,text=True,env={'MAXC':'25'}).stdout.strip().split('\n')
    last=out[-1] if out else ''
    if last.startswith('BAD'):
        C['BAD']+=1; print('BAD after',len(out)-1,'cycles from',V, '| prev', out[-2][:120] if len(out)>1 else '')
    else: C['ok']+=1
print(C)
