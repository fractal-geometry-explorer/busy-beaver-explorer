from sim3 import parse, M3
T=parse(M3); tape={}; h=0; q='A'; n=0; found=[]
targets={'0'+'10'*a+'1':a for a in (6,103,157)}
while n<5*10**6:
    if q=='E' and (not tape or h<min(tape)):
        w=''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1))
        if w in targets: print('A(%d) at step %d'%(targets[w],n))
        if w=='0'+'10'*157+'1': break
    s=tape.get(h,0); t=T[(q,s)]
    w,d,q=t
    if w: tape[h]=1
    else: tape.pop(h,None)
    h+=d; n+=1
