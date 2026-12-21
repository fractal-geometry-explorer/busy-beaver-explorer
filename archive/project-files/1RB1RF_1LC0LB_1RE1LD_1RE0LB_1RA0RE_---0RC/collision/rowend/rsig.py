import subprocess, random, sys
P=subprocess.Popen(['./epo2'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def epoch(X,c,arr,N):
    P.stdin.write('%s %d %d %d -1\n'%(X or '-',c,arr,N)); P.stdin.flush()
    r=P.stdout.readline().split()
    return (None if r[0]!='X' else ('' if r[2]=='-' else r[2]))
bad=0
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    random.seed(seed)
    X=random.choice(['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101'])
    alpha=1+random.random()
    for k in range(int(sys.argv[3])):
        c=int(alpha*2**k); arr=random.random()<0.5; N=int(sys.argv[4])+random.randint(0,8)
        X=epoch(X,c,arr,N)
        if X is None: bad+=1; break
print('bad',bad)
