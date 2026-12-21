# Check every base rule of PR 93 (T3 table) for D0 steps whose left cell is 1 or unknown (would be a U detour halt).
T3="1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---"
TM={}
for q,row in enumerate(T3.split('_')):
    for b in (0,1):
        t=row[3*b:3*b+3]
        if t[0]!='-': TM[('ABCDEF'[q],b)]=(int(t[0]),1 if t[1]=='R' else -1,t[2])
D=lambda n:[1]+[1,1]*n+[0,0]
S=lambda n:[1]+[0,1]*(1+n)
PL=lambda n:[1,0]*(n+4)+[1,1]*n+S(0)+S(0)
Z=['0']*0
def cfg(left,state,mode,right,lunk=True,runk=True):
    # left: outward list; mode 'R': head on right[0]; 'L': head on left[0]
    L=list(left)+(['X'] if lunk else [0]*400)
    R=list(right)+(['Y'] if runk else [0]*400)
    tape=L[::-1]+R; 
    p=len(L) if mode=='R' else len(L)-1
    return tape,p,state
def CfgR(l,r,**k): return cfg(l,'A','R',[0,1,0,0]+r,**k)
def CfgL(l,r,**k): return cfg(l,'B','L',[1]+r,**k)
def CfgJ(l,r,**k): return cfg(l,'C','L',[1,0,0]+r,**k)
def run(name,c):
    tape,p,q=c; flags=[]; n=0
    while n<20000:
        if p<0 or p>=len(tape) or tape[p] in ('X','Y'): break
        b=tape[p]
        if (q,b) not in TM: flags.append('T3HALT'); break
        if q=='D' and b==0:
            lc=tape[p-1] if p>0 else 'X'
            if lc!=0: flags.append((n,'D0 left=%s'%lc))
        nb,d,nq=TM[(q,b)]; tape[p]=nb; p+=d; q=nq; n+=1
    return n,flags
rules=[]
P=range(0,5)
for n in P:
    rules+= [('scanR',n,cfg([], 'A','R',[0,1]+[1,1]*n)),('scanB',n,cfg([0,1]*n,'B','L',[])),
             ('scanB0',n,cfg([0]+[1,0]*n,'B','L',[],lunk=False)),('scanC',n,cfg([1,0]*n,'C','L',[])),
             ('scanPair',n,cfg([],'A','R',[0,1]+[0,1,0,1]*n)),('ones',n,cfg([],'A','R',[1]*n)),('ones2',n,cfg([],'A','R',[1,1]*n)),
             ('ones2_1',n,cfg([],'A','R',[1]+[1,1]*n)),
             ('right',n,CfgR([],D(n))),('left',n,CfgL(S(n),[])),('even',n,CfgR([],[1,1]*(1+n)+[0,0])),
             ('restart',n,CfgL([1,0]*(1+n)+[1,1,1],[])),('overflow2',n,CfgL([1,0]*(1+n)+[1,1],[],lunk=False)),
             ('leftJ',n,CfgJ(S(n),[])),('turnB',n,CfgL([1,1],D(n))),('turnJ',n,CfgJ([1,0]*n+[1,1,1],[])),
             ('finishP',n,CfgL([1,0]*(1+n)+[0,1]+S(0),[])),
             ('defect_blankS',n,CfgR([],[1,0]+D(1+n)+[0,0])),('paired',n,CfgR([],[1,0]*(2*n)+D(1))),('paired0',n,CfgR([],[1,0]*(2*n)+D(0))),
             ('pairR',n,CfgR([],[1,0]+D(2+n)+D(2+n))),('zeroL_D10_S',n,CfgL([],D(1+n)+[1,0],lunk=False)),('zeroL_J_mid',n,CfgJ([],D(n),lunk=False))]
    for m in P:
        rules+=[('overflow1',(n,m),CfgL([1,0]*(1+n)+[1],D(m),lunk=False)),('defect0',m,CfgR([],[1,0]+D(0)+[1]+[1,1]*m+[0])),
                ('defect1',m,CfgR([],[1,0]+D(1)+[1]+[1,1]*m+[0])),('defect2',(n,m),CfgR([],[1,0]+D(2+n)+[1]+[1,1]*m+[0])),
                ('zeroL_DD',(n,m),CfgL([],D(n)+D(m),lunk=False)),('paired_k',(n,m),CfgR([],[1,0]*(2*n)+D(m)))]
rules+=[('blank',0,CfgR([],[0,0,0])),('collision',0,CfgL([0,0,1,1,0,1],[])),('defect_blank0',0,CfgR([],[1,0]+D(0)+[0,0])),
        ('emptyR',0,CfgR([],[],runk=False)),('collide',0,CfgR([],[1,0]+D(0)+D(0))),('zeroL_D10_0',0,CfgL([],D(0)+[1,0],lunk=False)),
        ('zeroL_1',0,CfgL([1],[],lunk=False))]
if __name__=='__main__':
  bad=0
  for name,par,c in rules:
    n,fl=run(name,c)
    if fl: bad+=1; print(name,par,'steps',n,fl[:4])
  print('rules checked',len(rules),'flagged',bad)
