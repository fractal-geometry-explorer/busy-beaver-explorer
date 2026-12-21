import sys,collections
sys.path.insert(0,'/mnt/project-files/notes/item26')
from call import T
from parse import parse
W=sys.argv[1]
tape=collections.defaultdict(int); p=0; st=4; tape[1]=1; tape[2]=0
for i,c in enumerate(W): tape[3+i]=int(c)
L,rest=parse(W); B=[3]
for j,x in L: B.append(B[-1]+2*j+2)
seqs={b:[] for b in B}; pend={}
t=0
while True:
    r=T.get((st,tape[p]))
    if r is None: break
    old=p; tape[p]=r[0]; p+=r[1]; st=r[2]; t+=1
    if r[1]==1 and p in seqs: pend[p]='ABCDEF'[st]
    if r[1]==-1 and old in seqs: seqs[old].append(pend.get(old,'?')+'ABCDEF'[st])
print('halt t',t,'pos',p)
for b in B: 
    s=seqs[b]; n=0
    while n<len(s) and s[n]=='BE': n+=1
    print(b, n, ' '.join(s[n:]))
lo=min(tape); print(''.join(str(tape[k]) for k in range(lo,3)),'|',''.join(str(tape[k]) for k in range(3,max(tape)+1)))
