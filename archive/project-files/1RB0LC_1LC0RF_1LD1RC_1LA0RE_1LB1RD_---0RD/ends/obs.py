import sys
TM='1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD'
T={}
for s,part in enumerate(TM.split('_')):
    for r in range(2):
        x=part[3*r:3*r+3]
        T[(s,r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def run(tape,pos,st,maxsteps,stop):
    t=dict(enumerate(tape)); n=0
    while n<maxsteps:
        r=T[(st,t.get(pos,0))]
        if r is None: return 'HALT',t,pos,st,n
        t[pos]=r[0]; pos+=r[1]; st=r[2]; n+=1
        if stop(t,pos,st,n): break
    return 'ok',t,pos,st,n
def show(t,pos,st,lo,hi):
    return ''.join(('[%s>'%'ABCDEF'[st] if x==pos else '')+str(t.get(x,0)) for x in range(lo,hi))
