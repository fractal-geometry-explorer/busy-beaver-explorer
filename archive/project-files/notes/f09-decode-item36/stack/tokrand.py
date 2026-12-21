import sys,random; sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/py'); import stack
seps=sys.argv[1].split(','); gmin=int(sys.argv[2]); gmax=int(sys.argv[3]); trials=int(sys.argv[4]); P=int(sys.argv[5])
rnd=random.Random(int(sys.argv[6]))
halts=0; ex=[]
for t in range(trials):
    w=''
    for i in range(rnd.randint(2,12)):
        w+='13'*rnd.randint(gmin,gmax)+rnd.choice(seps)
    w+='13'*rnd.randint(gmin,gmax)+'14'*rnd.randint(1,8)+'13'
    c=rnd.choice([1,4]); M=[int(ch) for ch in w]
    for p in range(P):
        r=stack.pass_map(c,M)
        if isinstance(r,str): halts+=1; ex.append((c,w)); break
        c,M=r
print('seps',seps,'gap',gmin,gmax,'halts',halts,'/',trials)
for e in ex[:3]: print('  ',e)
