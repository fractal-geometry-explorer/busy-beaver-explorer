import sys,time,pickle
P='/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/model/inv2/'
src=open(P+'rsim2.py').read()
exec(src.split("WS=pickle")[0])
exec("def predict"+src.split("def predict")[1].split("print('===")[0])
EV=[]
def run2(W):
    v=wv([1,1,2,1,1,0,0]); n=6; i=0; carry=6; lastodd=None
    while True:
        if i>=len(W): Z=10**(10**5); nxt=None
        else: Z=W[i][1]-carry; nxt=W[i+1] if i+1<len(W) else None
        carry=0
        if nxt is not None and W[i:i+4]==TAIL:
            if lastodd: EV.append(('odd->tail',)+lastodd)
            lastodd=None
            r=count(v,n,3)
            if r[0]!='ok': return
            v,n=r[1],r[2]; v=64*(v)+16; n+=3; i+=4; carry=6; continue
        incs=Z//2 if Z%2==0 else (Z-1)//2
        if lastodd: EV.append(('odd->gap',)+lastodd+(incs,))
        lastodd=None
        r=count(v,n,incs)
        if r[0]!='ok': return
        v,n=r[1],r[2]
        if Z%2==1: lastodd=(v,n); v-=2; carry=4
        v*=4; n+=1; i+=2
WS=pickle.load(open(P+'W9.pkl','rb')); W=WS[1][6:]
NR=int(sys.argv[1])
for k in range(1,NR+1):
    wall,Wp,fl=predict(W)
    FLAGS.clear();MM.clear();CONS[0]=0
    run2(W)
    W=[[0,wall+19],[1,6]]+Wp
pickle.dump(EV,open('/tmp/gc/oddev_real.pkl','wb'))
from collections import Counter
print(len(EV), Counter(e[0] for e in EV))
small=[e for e in EV if e[0]=='odd->gap' and e[3]<300]
print('odd->gap with <300 incs:',len(small), sorted(set((e[3],e[2]) for e in small))[:30])
