import sys, itertools
TMS={'ours':"1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA",'tm428':"1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA"}
def parse(s):
    t={}
    for i,blk in enumerate(s.split('_')):
        for b in (0,1):
            x=blk[3*b:3*b+3]; t[('ABCDEF'[i],b)]=None if x[0]=='-' else (int(x[0]),x[1],x[2])
    return t
bt={'m':[1,1,1,1,1,0],'0':[1,1,1,1,1],'1':[1,1,0,1,1,1,0],'2':[1,1,0,1,1,1],'3':[1,1,0,0,1,1,1,0]}
dec={'m':[1,1,0,1,1,0,1],'0':[1,0,1,1,0,1],'1':[1,1,0,1,1,1,0,1],'2':[1,0,1,1,1,0,1],'3':[1,1,0,1,1,1,1,0,1]}
Rl={'m':[1,1,1,0,1,1,0],'0':[1,1,0,1,1,0],'1':[1,1,1,0,1,1,1,0],'2':[1,1,0,1,1,1,0],'3':[1,1,1,0,1,1,1,1,0]}
Er={'m':[0,0,0,1,1,1,0,1,1,1],'0':[0,0,0,1,1,1,1,1,1],'1':[0,0,0,0,1,1,1,0,1,1,1],'2':[0,0,0,0,1,1,1,1,1,1],'3':[0,0,0,0,0,1,1,1,0,1,1,1]}
Erp={d:Er[d][1:] for d in Er}  # Er' : [0]*>Er = [0;0;0;0]*>Er' ... check below
def run(tm,L,q,R,target,maxs=200000):
    # L: near-first list, R: head-first list; returns True if reaches target exactly without escaping
    L=list(L); R=list(R); 
    tL,tq,tR=target
    for s in range(maxs+1):
        if q==tq and L==list(tL) and R==list(tR) and s>0: return ('ok',s)
        if not R: return ('escR',s)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',s)
        w,d,n=x; R[0]=w
        if d=='R':
            L.insert(0,R.pop(0))
        else:
            if not L: return ('escL',s)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',maxs)
Erp={d:([0]+Er[d])[4:] for d in Er}
def LEFT(*parts):
    out=[]
    for p in reversed(parts): out+=p
    return out
def cfg(left,q,right,lhead=False):
    if lhead: return (left[1:],q,[left[0]]+right)
    return (left,q,right)
EXT=[1,1,0,1,1,0,1,1,1]; OVT=[0,0,0,0,1,1,1,1,1,1,1,0,1,1,1]
def rules(SA):
    R={}
    for d in 'm012':
        R['decode1_'+d]=(cfg([], 'C', bt[d]+[1]), cfg(dec[d],'C',[]))  # l <* dec d : dec d near-first?? see note
    for d in 'm0123':
        R['erase1_'+d]=(cfg(Rl[d],SA,[0,0,0,0]), cfg([],SA,[0]+Er[d]))
    R['low1']=(cfg([1,0,1,1,1,0,1,1,1,0],'C',[0,0]), cfg([],SA,[0,0,0,0,0,1,1,1,1,1,1,1]))
    R['turn1']=(cfg([0],SA,[0,0,0,0]+Erp['1']), cfg([1,1,0,1,1,1,0,0,1,1,1],'C',[1,1]))
    R['turn2']=(cfg([0],SA,[0,0,0,0]+Erp['2']), cfg([1,0,1,1,1,0,0,1,1,1],'C',[1,1]))
    R['lowexit1']=(cfg([],'C',[1,1,0,1,1,1,1,1,1,1]), cfg([1,0,1,1,0,1,1,1,0,1],'C',[]))
    R['fast']=(cfg([1,0,1,1,0],'C',[0,0]), cfg([1,0,1,1,1,0,1],'C',[]))
    R['low3']=(cfg([1,0,1,1,1,0,1,1,1,1,0],'C',[0,0]), cfg([],SA,[0,0,0,0,0,0,1,1,1,1,1,1,1]))
    R['exit3_0']=(cfg(dec['0'],'C',[1,1,0,0,1,1,1,1,1,1,1]), cfg([1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1],'C',[]))
    R['exit3_2']=(cfg(dec['2'],'C',[1,1,0,0,1,1,1,1,1,1,1]), cfg([1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,1,0,1],'C',[]))
    R['trig_m']=(cfg(dec['m'],'C',[1,1,0,0,1,1,1,1,1,1,1]), cfg([1],SA,[0]+Er['0']+[1]*7))
    R['trig_1']=(cfg(dec['1'],'C',[1,1,0,0,1,1,1,1,1,1,1]), cfg([1],SA,[0]+Er['2']+[1]*7))
    R['exitT']=(cfg([],'C',[1]*9), cfg([1,0,1,1,0,1,1,0,1],'C',[]))
    R['fire2']=(cfg([1,0],'C',bt['3']+[1]), cfg(LEFT([1,1,0,1],dec['m']),'C',[]))
    R['fire3_m']=(cfg([1,1,0,1,1,0],'C',bt['3']), cfg([],SA,[0]+Er['0']+[1,1,1,0]))
    R['fire3_1']=(cfg([1,1,0,1,1,1,0],'C',bt['3']), cfg([],SA,[0]+Er['2']+[1,1,1,0]))
    R['turnL']=(cfg(LEFT([0],[1,1,1,0]),SA,[0,0,0,0]), cfg(LEFT([1,1,1],[1,1,0,0]),'C',[1,1]))
    R['detach']=(cfg([1,1,0,0],'C',bt['3']+[1]), cfg(LEFT(EXT,[1,1,0,0]),'C',[]))
    R['top3']=(cfg(LEFT([1],[0]),SA,[0,0,0,0]+Erp['3']), cfg([],SA,OVT,lhead=False))  # l <{{SA}} OVT: head on hd l -> unknown
    R['mark']=(cfg([1,1,0,1],SA,[0,0,0,0]), cfg([],SA,[1,0,1,1,1,1,1,1]))
    R['absorb']=(cfg([1,0],'C',[1]*6), cfg(LEFT([1,1,0,1,1,0],[1,0]),'C',[]))
    R['opening']=(cfg([1,0],'C',[0,1,1,1,1,1,1,1,0,1]), cfg(LEFT([0,0],[1,1,0,1,1,1],[1,1,0,0]),'C',[]))
    R['rs_open']=(cfg(LEFT([1,1,0],[0,0],[1,1,1]),SA,[0]*8), cfg([1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0],'C',[]))
    R['low9']=(cfg([1,0,1,1,1,0,1,1,1,1,1,1,1,1,1,0],'C',[0,0]), cfg([],SA,[0]*11+[1]*7))
    R['trig_mg']=(cfg(dec['m'],'C',[1,1,0,0]), cfg([1],SA,[0]+Er['0']))
    R['trig_1g']=(cfg(dec['1'],'C',[1,1,0,0]), cfg([1],SA,[0]+Er['2']))
    R['e2_0']=(cfg(dec['0'],'C',[1,1,0,0,0,0]), cfg([1],SA,[0]+Er['2']))
    R['e2_2']=(cfg(dec['2'],'C',[1,1,0,0,0,0,0]), cfg([1],SA,[0]*6+[1]*6+[0]))
    R['e3_0']=(cfg(dec['0'],'C',[1,1,0,0,1,1,1,1,1,1,0,1,1,1,1,1,1,1]), cfg([1,0,1,1,0,1,1,1,0,1,1,0,1,1,0,1,1,1,0,1,1,1,0,1],'C',[]))
    return R
if __name__=='__main__':
    for name in ('tm428','ours'):
        tm=parse(TMS[name])
        for SA in 'AF':
            R=rules(SA); res={k:run(tm,*a,b) for k,(a,b) in R.items()}
            print(name,SA,sum(r[0]=='ok' for r in res.values()),'/',len(res))
            if name=='ours' or True: print('  fail:',[k+':'+v[0] for k,v in res.items() if v[0]!='ok'])
