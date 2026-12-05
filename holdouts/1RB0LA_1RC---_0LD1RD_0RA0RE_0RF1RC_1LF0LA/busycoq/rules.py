# Simulation check of the fixed-shape hypotheses of busycoq PR_TranslatedCounter.v (Section Gen) for any table.
# usage: python3 rules.py SA TABLE...   (SA = the erasing state: A for the holdout and busycoq TM1, F for TM2)
# Prints the rules whose run does not reach the stated target inside the window ("exhaust" needs EXT1: see spec in README).
import sys
bt={'Dm':[1,1,1,1,1,0],'D0':[1,1,1,1,1],'D1':[1,1,0,1,1,1,0],'D2':[1,1,0,1,1,1],'D3':[1,1,0,0,1,1,1,0]}
dec={'Dm':[1,1,0,1,1,0,1],'D0':[1,0,1,1,0,1],'D1':[1,1,0,1,1,1,0,1],'D2':[1,0,1,1,1,0,1],'D3':[1,1,0,1,1,1,1,0,1]}
Rl={'Dm':[1,1,1,0,1,1,0],'D0':[1,1,0,1,1,0],'D1':[1,1,1,0,1,1,1,0],'D2':[1,1,0,1,1,1,0],'D3':[1,1,1,0,1,1,1,1,0]}
Er={'Dm':[0,0,0,1,1,1,0,1,1,1],'D0':[0,0,0,1,1,1,1,1,1],'D1':[0,0,0,0,1,1,1,0,1,1,1],'D2':[0,0,0,0,1,1,1,1,1,1],'D3':[0,0,0,0,0,1,1,1,0,1,1,1]}
Erp={'Dm':[1,1,1,0,1,1,1],'D0':[1,1,1,1,1,1],'D1':[0,1,1,1,0,1,1,1],'D2':[0,1,1,1,1,1,1],'D3':[0,0,1,1,1,0,1,1,1]}
EXT=[1,1,0,1,1,0,1,1,1]; OVT=[0,0,0,0,1,1,1,1,1,1,1,0,1,1,1]
def parse(t):
    T={}
    for q,row in zip('ABCDEF',t.split('_')):
        for b in (0,1):
            x=row[3*b:3*b+3]; T[(q,b)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
    return T
# config: (L, q, dir, R) ; dir '>' head reads R[0]; '<' head reads L[-1]
def norm(L,q,d,R):
    L=L[::-1] if not isinstance(L,tuple) else [x for p in L for x in p[::-1]]
    W=L+R; h=len(L) if d=='>' else len(L)-1
    return W,h,q
def run(T,start,target,lim=100000):
    W,h,q=norm(*start); W=list(W); Wt,ht,qt=norm(*target)
    if len(Wt)!=len(W): return 'lenmismatch'
    for n in range(lim+1):
        if q==qt and h==ht and W==Wt and n>0: return n
        if n>0 and q==qt and h==ht and W==Wt: return n
        if h<0 or h>=len(W): return 'out@%d'%n
        tr=T[(q,W[h])]
        if tr is None: return 'HALT@%d'%n
        W[h]=tr[0]; h+=tr[1]; q=tr[2]
    return 'limit'
def rules(SA):
    R={}
    for d in ['Dm','D0','D1','D2']:
        R['decode1_'+d]=(([],'C','>',bt[d]+[1]),(dec[d],'C','>',[]))
    for d in bt:
        R['erase1_'+d]=((Rl[d],SA,'>',[0,0,0,0]),([],SA,'>',[0]+Er[d]))
    R['low1']=(([1,0,1,1,1,0,1,1,1,0],'C','>',[0,0]),([],SA,'>',[0,0,0,0,0,1,1,1,1,1,1,1]))
    R['turn1']=(([0],SA,'>',[0,0,0,0]+Erp['D1']),([1,1,0,1,1,1,0,0,1,1,1],'C','>',[1,1]))
    R['turn2']=(([0],SA,'>',[0,0,0,0]+Erp['D2']),([1,0,1,1,1,0,0,1,1,1],'C','>',[1,1]))
    R['lowexit1']=(([],'C','>',[1,1,0,1,1,1,1,1,1,1]),([1,0,1,1,0,1,1,1,0,1],'C','>',[]))
    R['fast']=(([1,0,1,1,0],'C','>',[0,0]),([1,0,1,1,1,0,1],'C','>',[]))
    R['low3']=(([1,0,1,1,1,0,1,1,1,1,0],'C','>',[0,0]),([],SA,'>',[0,0,0,0,0,0,1,1,1,1,1,1,1]))
    R['exit3_0']=((dec['D0'],'C','>',[1,1,0,0,1,1,1,1,1,1,1]),([1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1],'C','>',[]))
    R['exit3_2']=((dec['D2'],'C','>',[1,1,0,0,1,1,1,1,1,1,1]),([1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,1,0,1],'C','>',[]))
    R['trig_m']=((dec['Dm'],'C','>',[1,1,0,0,1,1,1,1,1,1,1]),([1],SA,'>',[0]+Er['D0']+[1]*7))
    R['trig_1']=((dec['D1'],'C','>',[1,1,0,0,1,1,1,1,1,1,1]),([1],SA,'>',[0]+Er['D2']+[1]*7))
    R['exitT']=(([],'C','>',[1]*9),([1,0,1,1,0,1,1,0,1],'C','>',[]))
    R['fire2']=(([1,0],'C','>',bt['D3']+[1]),(([1,1,0,1],dec['Dm']),'C','>',[]))
    R['fire3_m']=(([1,1,0,1,1,0],'C','>',bt['D3']),([],SA,'>',[0]+Er['D0']+[1,1,1,0]))
    R['fire3_1']=(([1,1,0,1,1,1,0],'C','>',bt['D3']),([],SA,'>',[0]+Er['D2']+[1,1,1,0]))
    R['turnL']=((([0],[1,1,1,0]),SA,'>',[0,0,0,0]),(([1,1,1],[1,1,0,0]),'C','>',[1,1]))
    R['detach']=(([1,1,0,0],'C','>',bt['D3']+[1]),((EXT,[1,1,0,0]),'C','>',[]))
    R['top3']=((([1],[0]),SA,'>',[0,0,0,0]+Erp['D3']),([],SA,'<',OVT)) # l <{{SA}} OVT: head reads top of l -> outside; handle
    R['era1']=(([1],SA,'<',[]),([],SA,'<',[0]))
    R['exhaust']=((([1,1,0],[0],[1,1],[0],[1,1,1,0],[1,1,1,0,1,1,1,1,0],[1,0]),'C','>',[0]*7),([1,1,0],SA,'>',[0]*10+[1]*12+['EXT1']))
    R['mark']=(([1,1,0,1],SA,'>',[0,0,0,0]),([],SA,'>',[1,0,1,1,1,1,1,1]))
    R['absorb']=(([1,0],'C','>',[1]*6),(([1,1,0,1,1,0],[1,0]),'C','>',[]))
    R['opening']=(([1,0],'C','>',[0,1,1,1,1,1,1,1,0,1]),(([0,0],[1,1,0,1,1,1],[1,1,0,0]),'C','>',[]))
    R['rs_open']=((([1,1,0],[0,0],[1,1,1]),SA,'>',[0]*8),([1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0],'C','>',[]))
    R['low9']=(([1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0],'C','>',[0,0]),([],SA,'>',[0]*11+[1]*7))
    R['trig_mg']=((dec['Dm'],'C','>',[1,1,0,0]),([1],SA,'>',[0]+Er['D0']))
    R['trig_1g']=((dec['D1'],'C','>',[1,1,0,0]),([1],SA,'>',[0]+Er['D2']))
    R['e2_0']=((dec['D0'],'C','>',[1,1,0,0,0,0]),([1],SA,'>',[0]+Er['D2']))
    R['e2_2']=((dec['D2'],'C','>',[1,1,0,0,0,0,0]),([1],SA,'>',[0,0,0,0,0,0,1,1,1,1,1,1,0]))
    R['e3_0']=((dec['D0'],'C','>',[1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,1,1,1]),([1,0,1,1,0,1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1],'C','>',[]))
    return R
def check(tm,SA):
    T=parse(tm); out={}
    for k,(s,t) in rules(SA).items():
        if k=='exhaust': out[k]='skip(EXT1)'; continue
        if k=='top3':
            # target: l <{{SA}} OVT : head on top of l (index -1 relative); allow by adding a dummy left cell
            s=(([9],)+s[0],)+s[1:]; t=([9],SA,'<',OVT)
        if k=='era1':
            s=(([9],[1]),SA,'<',[]); t=([9],SA,'<',[0])
        out[k]=run(T,s,t)
    return out
if __name__=='__main__':
    for tm in sys.argv[2:]:
        r=check(tm,sys.argv[1]); bad={k:v for k,v in r.items() if not isinstance(v,int)}
        print(tm,'ok',sum(isinstance(v,int) for v in r.values()),'bad',bad)
