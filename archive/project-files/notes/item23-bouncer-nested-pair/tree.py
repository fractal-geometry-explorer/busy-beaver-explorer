import sys, pickle
TM=sys.argv[1]; START=sys.argv[2]; MAXD=int(sys.argv[3])
rules={}
for qi,part in enumerate(TM.split('_')):
    for s in range(2):
        t=part[3*s:3*s+3]
        if t[2]!='-': rules[('ABCDEF'[qi],s)]=(int(t[0]),1 if t[1]=='R' else -1,t[2])
configs=set()
def rec(tape,pos,q,depth):
    # tape: known region list, pos index in it; left of index 0 unknown
    tape=list(tape)
    steps=0
    while True:
        end=len(tape)
        while end>pos+1 and tape[end-1]==0: end-=1
        cfg=(''.join(map(str,tape[:pos])),q,tape[pos],''.join(map(str,tape[pos+1:end])))
        if cfg in configs and steps>0:  # already explored from here
            return
        configs.add(cfg)
        s=tape[pos]
        if (q,s) not in rules: print('HALT',cfg); return
        w,d,q2=rules[(q,s)]; tape[pos]=w; pos+=d; q=q2; steps+=1
        if pos==len(tape): tape.append(0)
        if q==START and all(c==0 for c in tape[pos:]): 
            configs.add((''.join(map(str,tape[:pos])),q,0,'')); return
        if pos<0:
            if depth>=MAXD: return
            for x in (0,1): rec([x]+tape,0,q,depth+1)
            return
sys.setrecursionlimit(100000)
rec([0],0,START,0)
print(len(configs))
pickle.dump(configs,open(f'cfg_{START}_{MAXD}.pkl','wb'))
