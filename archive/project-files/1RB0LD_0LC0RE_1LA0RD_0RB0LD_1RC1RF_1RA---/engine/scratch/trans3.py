import sys
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
li=int(sys.argv[1]); A=int(sys.argv[2]); ts=[int(x) for x in sys.argv[3].split(',')]
f=open('/tmp/w/preov.txt').read().split('\n')[li].split(); lo=int(f[2]); p=int(f[3]); s=f[4]; cells=f[6]
OFF=1000; tape=[0]*(len(cells)+4000)
for i,c in enumerate(cells): tape[OFF+lo+i]=int(c)
p+=OFF; t=0; ov=None
def show(lbl):
    hi=max(i for i,v in enumerate(tape) if v)
    print(f'{lbl:>10} {s} h={p-OFF:4d} |'+''.join(('*' if i==p else '')+str(tape[i]) for i in range(A+OFF,hi+2)))
show('start')
while True:
    if ov is None and p<lo+OFF: ov=t; show('ov')
    if ov is not None and t-ov in ts: show(t-ov)
    if ov is not None and t-ov>max(ts): break
    tr=T[(s,tape[p])]; tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1
