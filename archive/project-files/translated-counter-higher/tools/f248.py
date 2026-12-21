from half2 import T,Rl,sp
import sys
INV={(2,3):'m',(2,2):'0',(3,3):'1',(3,2):'2',(4,3):'3'}
F={}
F[248]=[3, 3, 2, 2, 3, 2, 3, 3, 3, 2, 2, 3, 3, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 2, 3, 2, 3, 3, 3, 2, 2, 2, 3, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 2, 3, 4, 3, 3, 3]
F[56]=[3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 3, 2, 2, 2, 2, 2, 3, 2, 3, 3, 2, 2, 2, 3, 4, 3]
def build(toks,G=[200]):
    l0=[1]*3+[0]+[1]*50
    left=l0+[0]
    for t in toks: left+=[0]+[1]*t
    left+=[0,0,1,1,1,0]
    right=[0,0,0]
    for g in G: right+=[0]*g+[1]*6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    return tape,len(left)
def run(toks,steps=2000000,show=8):
    tape,L=build(toks); h=-1;q=0;n=0
    lo=-L+54
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2 and tape.get(h-1)==1 and tape.get(h-2)==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0 and h>0:
            i=lo
            while tape.get(i,0)==1: i+=1
            i+=1; tk=[]
            ok=True
            while i<h-2:
                if tape.get(i,0)!=0: ok=False;break
                i+=1;c=0
                while i<h-2 and tape.get(i,0)==1: c+=1;i+=1
                tk.append(c)
            if not ok: continue
            if len(tk)%2: lab='L'+''.join(INV.get((tk[j],tk[j+1]),'?') for j in range(1,len(tk)-1,2))
            else: lab='T'+''.join(INV.get((tk[j],tk[j+1]),'?') for j in range(0,len(tk)-1,2))
            if '?' in lab: continue
            print(st,h,lab); n+=1
            if n>=show: return
run(F[int(sys.argv[1])])
