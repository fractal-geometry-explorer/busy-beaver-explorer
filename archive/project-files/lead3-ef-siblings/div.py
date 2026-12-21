import sys
def parse(s):
    t={}
    for i,row in enumerate(s.split('_')):
        for b in range(2):
            tr=row[3*b:3*b+3]
            t[(chr(65+i),b)]=None if tr[2]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,tr[2])
    return t
ms=sys.argv[1:]
T=[parse(m) for m in ms]
tape=[{} for _ in ms];pos=[0]*len(ms);st=['A']*len(ms)
cnt=[0]*len(ms)
for step in range(10**6):
    for k in range(len(ms)):
        s=st[k];b=tape[k].get(pos[k],0)
        if s=='F' and b==1: cnt[k]+=1
        tr=T[k][(s,b)]
        if tr is None: print('halt',k,step);sys.exit()
        tape[k][pos[k]]=tr[0];pos[k]+=tr[1];st[k]=tr[2]
    if len(set((st[k],pos[k],tuple(sorted((x,y) for x,y in tape[k].items() if y))) for k in range(len(ms))))>1:
        print('diverge at',step+1,st,pos);break
    
print(cnt)
