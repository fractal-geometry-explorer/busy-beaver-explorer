from half2 import T,Rl,sp
import sys
def frozen(ws,d0,ks=[30,126]):
    l0=[1]*3+[0]+[1]*50
    left=l0+sp([0],[1,1,1,0])+sp(*[Rl[d] for d in ws])+sp(Rl[d0])+sp([0,0],[0,1,1,1])
    right=[0,0,0]
    for k in ks: right+=[0]*k+[1]*6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    return tape,len(left)
def firstQ(ws,d0,steps=400):
    tape,L=frozen(ws,d0); h=-1;q=0
    for st in range(steps):
        if q==0 and st>20:
            # right: 0^m 1^7 0
            m=0
            while tape.get(h+m,0)==0 and m<40: m+=1
            n=0
            while tape.get(h+m+n,0)==1: n+=1
            if n==7 and tape.get(h+m+n,0)==0 and tape.get(h-1)==1:
                # left tokens after wall
                i=-L+54+1; toks=[]
                while i<h:
                    i+=1; c=0
                    while i<h and tape.get(i,0)==1: c+=1;i+=1
                    toks.append(c)
                return st,m,toks
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
for ws in ['01','2m','m0']:
  for d0 in 'm0123':
    print(ws,d0,firstQ(ws,d0))
