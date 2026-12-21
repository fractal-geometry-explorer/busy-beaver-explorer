import pickle,sys
ARGS=sys.argv[1:]; sys.argv=['x']
from driver2 import *
W=(1,0,1,1,1,1,1,1,1);W2=(1,1,1,1,0,1,1,1,1);KR=40;MARGIN=6
def blocks(c): return [j for j,(w,n) in enumerate(c[1]) if (w==W or w==W2) and n>=50]
def bigs(c): return [c[1][j][1] for j in blocks(c)]
st=pickle.load(open('pre18.pkl','rb')); c=st['c']; wts=st['w']; per=st['per']
from fractions import Fraction
A=bigs(c)[-KR:]
T=sorted((Fraction(A[i],wts[i]),KR-i) for i in range(KR)); tmin,kmin=T[0]
D0=max(0,(tmin.numerator//tmin.denominator)-MARGIN*per); D0-=D0%per
mode=ARGS[0]; m=int(ARGS[1]) if len(ARGS)>1 else 0
D=D0-m*per if mode=='shift' else D0
if mode=='swap':
    o=pickle.load(open('pre16.pkl','rb'))['c']; FAR=int(ARGS[1])
    # keep far FAR runs of c, near part from the ev16 config
    c=(o[0], list(o[1][:-FAR])+list(c[1][-FAR:]), o[2], o[3])
    A=bigs(c)[-KR:]
idx=blocks(c)[-KR:]; r=list(c[1])
for i,j in enumerate(idx):
    w,n=r[j]; r[j]=(w,n-D*wts[i]); assert r[j][1]>0
c=(c[0],r,c[2],c[3]); n=0
while n<400000:
    res,cmds,c=drive2(c,10); n+=len(cmds)
    if res!='MAXCMDS': print(mode,ARGS[1:],'D',D,'RES',res,'after',n,'L runs',len(c[0]),'R runs',len(c[1]),flush=True); break
else: print(mode,ARGS[1:],'no result after',n)
