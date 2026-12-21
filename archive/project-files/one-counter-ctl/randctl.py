import random,subprocess,sys,json
from multiprocessing import Pool
random.seed(int(sys.argv[2]))
NS=int(sys.argv[3])
def rand_machine():
    while True:
        g=[]
        for s in range(NS):
            for x in range(2):
                if s==0 and x==0: g.append('1RB'); continue
                g.append(random.choice('01')+random.choice('LR')+random.choice('ABCDEF'[:NS]))
        h=random.randrange(1,2*NS); g[h]='---'
        return '_'.join(''.join(g[2*s:2*s+2]) for s in range(NS))
def sim(m,n=5000):
    T={}
    for s,gg in enumerate(m.split('_')):
        for x in range(2):
            t=gg[3*x:3*x+3]; T[s,x]=None if t[0]=='-' else (int(t[0]),t[1]=='R',ord(t[2])-65)
    tape={};p=0;s=0
    for i in range(n):
        t=T[s,tape.get(p,0)]
        if t is None: return 'halt'
        tape[p]=t[0]; p+= 1 if t[1] else -1; s=t[2]
    return 'run'
def occ(*a): return subprocess.run(['./occ']+[str(x) for x in a],capture_output=True,text=True).stdout
def test(m):
    if sim(m)=='halt': return None
    # window only
    for k in range(0,8):
        if occ(m,k,7,7,'T',1,2000000).startswith('PROVED'): return (m,'window',k)
    for k in range(0,8):
        for rl in range(9):
            for rr in range(9):
                if rl==7 and rr==7: continue
                if occ(m,k,rl,rr,'T',int(sys.argv[4]),2000000).startswith('PROVED'): return (m,'counter',k,rl,rr)
    return (m,'none')
if __name__=='__main__':
    ms=[rand_machine() for _ in range(int(sys.argv[1]))]
    with Pool(4) as p:
        res=[r for r in p.map(test,ms) if r]
    from collections import Counter
    print(Counter(r[1] for r in res))
    json.dump(res,open('rand_%s_%s.json'%(NS,sys.argv[2]),'w'))
