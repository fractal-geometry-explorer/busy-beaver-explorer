TM='1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
T={}
for q,row in enumerate(TM.split('_')):
    for b in range(2):
        x=row[3*b:3*b+3]
        T[(q,b)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
Rl={'m':'1110110','0':'110110','1':'11101110','2':'1101110','3':'111011110'}
INV={v:k for k,v in Rl.items()}
def build(ws,d0,top='L',left1s=21):
    base='1'*left1s+('0'+'0111' if top=='L' else '0'+Rl[top][::-1])
    s=base+''.join(Rl[d][::-1] for d in ws)+Rl[d0][::-1]+'01'
    return s
def parse(left):
    if not left.endswith('01'): return None
    s=left[:-2]; toks=[]
    while True:
        m=re.search(r'0(1+)0(1+)$',s)
        if not m or m.group(0)[::-1] not in INV: break
        tok=m.group(0); toks.append(INV[tok[::-1]]); s=s[:-len(tok)]
    return toks[::-1],s
import re
def run(left,right,state=2,maxsteps=10**6,stop=None):
    L=list(left); R=list(reversed(right)); h=None
    # head on first cell of right
    head=R.pop() if R else '0'
    for step in range(maxsteps):
        t=T[(state,int(head))]
        if t is None: return ('HALT',step)
        w,d,ns=t
        if d==1:
            L.append(str(w)); head=R.pop() if R else '0'
        else:
            R.append(str(w)); head=L.pop() if L else '0'
        state=ns
        if stop and stop(L,head,R,state,step): return ('STOP',step,''.join(L),head,''.join(reversed(R)),state)
    return ('MAX',)
