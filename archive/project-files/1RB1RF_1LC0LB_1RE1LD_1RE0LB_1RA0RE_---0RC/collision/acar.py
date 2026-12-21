import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
AD={'1000':0,'1001':1,'1011':2}
def parse(X):
    ws=[X[i:i+4] for i in range(0,len(X),4)]
    i=len(ws)
    while i>0 and ws[i-1] in AD: i-=1
    return ' '.join(ws[:i]), [AD[w] for w in ws[i:]]
for i in range(9):
    X=CYC[3][0][i]; m=10**9; Fs=[]
    for c in range(1,301):
        X,m,_=sendS(X,m,'A')
        F,D=parse(X)
        if c<=12 or c in (50,100,300): Fs.append('%d:[%s]%s'%(c,F,''.join(map(str,D))+'|%d'%(m-10**9)))
    print(i, CYC[3][0][i]); print('   ', '\n    '.join(Fs))
