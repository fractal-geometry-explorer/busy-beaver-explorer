import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def rle(t,h,q):
    out=[];i=0
    while i<len(t):
        if i==h: out.append(q+'>'); 
        j=i
        while j<len(t) and t[j]==t[i] and (j==i or j!=h): j+=1
        out.append(str(t[i]) if j-i==1 else f"{t[i]}^{j-i}"); i=j
    return ' '.join(out)
def run(s,maxst=10**6,every=None,cond=None):
    w=S.build(s); pad=300
    tape=[0]*pad+[int(c) for c in w]+[0]*(pad*10)
    h,q,st=pad+len(w),'C',0
    while st<maxst:
        if q=='C' and tape[h]==0 and tape[h+1]==0 and tape[h+2]==0:
            lo=next(i for i in range(len(tape)) if tape[i]) ; hi=max(i for i in range(len(tape)) if tape[i])
            atend = not any(tape[h:])
            print(st, 'END' if atend else 'mid', S.parse_stack(tape,h) if atend else '', rle(tape[lo:max(hi+1,h+1)],h-lo,q))
            if atend and st>0: return
        t=S.T[(q,tape[h])]
        if t is None: print('HALT',st); return
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1
if __name__=='__main__':
    run(eval(sys.argv[1]))
