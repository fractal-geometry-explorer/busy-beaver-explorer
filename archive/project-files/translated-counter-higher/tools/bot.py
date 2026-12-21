import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from dsim import dleft,T
def bot(t,W,B,steps=3000):
    left,marks=dleft(t,W)
    R=[1,1]+B+[0]*8+[1]*7+[0]*40
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(R): tape[i]=c
    h=0;q=2
    for st in range(steps):
        if q==0 and h<=1 and st>0:
            return st,h,''.join(str(tape.get(i,0)) for i in range(h-3,h)),'|',''.join(str(tape.get(i,0)) for i in range(h,h+34))
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
if __name__=="__main__":
  for B,name in [([1,1,1,0,0,1,1,1],'x2'),([0,1,1,1,0,0,1,1,1],'x3')]:
    for W in ['1m','10','12','11','m2m','0']:
        print(name,W,bot('2',W,B))
def flow(t,W,B,steps=20000):
    left,marks=dleft(t,W)
    R=[1,1]+B+[0]*8+[1]*7+[0]*40
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(R): tape[i]=c
    h=0;q=2;ev=[];inz=True
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        z = h>=-3
        if z!=inz:
            ev.append((st,'IN' if z else 'OUT','ABCDEF'[q],''.join(str(tape.get(i,0)) for i in range(-12,0)),'|',''.join(str(tape.get(i,0)) for i in range(0,30))))
            inz=z
    return ev
