import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from half2 import T
DEC={'m':[1,1,0,1,1,0,1],'0':[1,0,1,1,0,1],'1':[1,1,0,1,1,1,0,1],'2':[1,0,1,1,1,0,1],'3':[1,1,0,1,1,1,1,0,1]}
TB={'1':[1,1,0,1,1,1,0,0],'2':[1,0,1,1,1,0,0],'L':[1,1,0,0]}
def spat(lst): return list(reversed(lst))
def dleft(t,W,wall=40):
    left=[1]*3+[0]+[1]*wall+spat(TB[t])
    marks=[]
    for d in W: marks.append(len(left)); left+=spat(DEC[d])
    return left,marks
def run(t,W,right,steps=5000,stopA=True):
    left,marks=dleft(t,W)
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    lastd=marks[-1]-len(left)   # start of last dec digit
    h=0;q=2
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if h<lastd-1:
            return st,'LEFT',q,''.join(('['+'ABCDEF'[q]+']' if i==h else '')+str(tape.get(i,0)) for i in range(lastd-12,20))
    return None
if __name__=='__main__':
    R=[1,1]+[1,1,1,0,0,1,1,1,0]+[0]*7+[1]*7+[0]*30
    for W in ['1m','10','12','11']:
        print(W, run('2',W,R))
