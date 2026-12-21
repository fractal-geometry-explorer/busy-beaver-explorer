import random, sys
T={('A',0):(1,1,'B'),('A',1):(0,1,'E'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(1,-1,'A'),('C',1):(1,-1,'D'),
   ('D',0):(1,-1,'C'),('D',1):(1,-1,'F'),('E',0):(0,-1,'C'),('E',1):(0,-1,'B'),('F',0):(1,-1,'E')}
def run(tail, maxsteps=10**7):
    tape=[0,1]*4+[1,1]+tail
    h=8; s='B'; arr=[]; prevmin=None; n=0
    while n<maxsteps:
        if h<0: return 'exit',s,arr,n
        if h>=len(tape): tape.append(0)
        k=(s,tape[h])
        if k not in T: return 'halt',s,arr,n
        w,d,s2=T[k]; tape[h]=w; h+=d; s=s2; n+=1
        if h==0 and d==-1:
            last=max([i for i,x in enumerate(tape) if x]+[0])
            arr.append((s,last,sum(tape),tuple(tape[:last+1])))
    return 'timeout',s,arr,n
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for trial in range(2000):
        nb=random.randint(0,12)
        tail=[]
        for _ in range(nb): tail+= [0]+[1]*random.choice([0,1,1,2,2,3,4])
        r,s,arr,n=run(tail)
        ls=[a[1] for a in arr]; os_=[a[2] for a in arr]
        if any(ls[i+1]>=ls[i] for i in range(len(ls)-1)):
            print('last not decr',tail,[(a[0],a[1],a[2]) for a in arr]); break
