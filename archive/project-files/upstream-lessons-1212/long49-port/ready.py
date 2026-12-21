import sys
sys.path.insert(0,'/tmp/l49'); from call import parse
T=parse(sys.argv[1]); N=int(sys.argv[2]); cnt=int(sys.argv[3])
tape={};pos=0;q='A';seen=0
for step in range(N):
    if q=='C' and tape.get(pos+1,0)==1 and tape.get(pos+2,0)==0 and all(v==0 for k,v in tape.items() if k<=pos):
        n=max(k for k in tape if tape[k]==1)
        print(step, ''.join(str(tape.get(i,0)) for i in range(pos+3,n+1)))
        seen+=1
        if seen>=cnt: break
    t=T[(q,tape.get(pos,0))]
    if t is None: print('halt',step);break
    w,d,q=t; tape[pos]=w; pos+=d
