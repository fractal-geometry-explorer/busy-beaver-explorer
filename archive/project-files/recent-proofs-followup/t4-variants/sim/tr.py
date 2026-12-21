import sys
sys.path.insert(0,'/tmp/t4v/s')
def mk(tab):
    TM={}
    for q,row in enumerate(tab.split('_')):
        for b in (0,1):
            t=row[3*b:3*b+3]
            if t[0]!='-': TM[('ABCDEF'[q],b)]=(int(t[0]),1 if t[1]=='R' else -1,t[2])
    return TM
D=lambda n:[1]+[1,1]*n+[0,0]
S=lambda n:[1]+[0,1]*(1+n)
def cfg(left,state,mode,right,lunk=True,runk=True):
    L=list(left)+(['X'] if lunk else [0]*300); R=list(right)+(['Y'] if runk else [0]*300)
    return L[::-1]+R,(len(L) if mode=='R' else len(L)-1),state
def CfgR(l,r,**k): return cfg(l,'A','R',[0,1,0,0]+r,**k)
def CfgL(l,r,**k): return cfg(l,'B','L',[1]+r,**k)
def CfgJ(l,r,**k): return cfg(l,'C','L',[1,0,0]+r,**k)
def show(tape,p,q):
    s=''.join(str(x) for x in tape[:p])+'['+q+':'+str(tape[p])+']'+''.join(str(x) for x in tape[p+1:])
    return s.strip('0') if False else s
def run(TM,c,maxn=100000,verbose=False):
    tape,p,q=c; n=0; ev=[]
    while n<maxn:
        if p<0 or p>=len(tape) or tape[p] in ('X','Y'): return 'END',n,show(tape,p,q) if 0<=p<len(tape) else (p,q,tape),ev
        b=tape[p]
        if (q,b) not in TM: return 'HALT',n,show(tape,p,q),ev
        if q=='D' and b==0 and tape[p-1]!=0: ev.append((n,'D0left',tape[p-1]))
        nb,d,nq=TM[(q,b)]; tape[p]=nb; p+=d; q=nq; n+=1
    return 'MAX',n,show(tape,p,q),ev
