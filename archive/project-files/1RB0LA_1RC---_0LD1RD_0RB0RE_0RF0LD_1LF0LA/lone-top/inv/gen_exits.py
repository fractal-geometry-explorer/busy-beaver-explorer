exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
ErS={d:Er[d] for d in Er}
DEEPS=[dec['2']+dec['0']+dec['1'], dec['m']+dec['m']+dec['2'], dec['1']+dec['2']+dec['0']+[1,1,0,0]]
TAILS=[[0,0,0,0,1,0,1,1]+[0]*30,[1,0,1,1,1,1,0,0]+[0]*30,[0]*40]
def outcome(e,Z,DEEP,TAIL):
    L=dec[e]+DEEP; R=[1,1]+Z+TAIL; q='C'; n0=len(Z)+2
    for s in range(20000):
        k=len(R)-len(TAIL)
        if q=='C' and R[-len(TAIL):]==TAIL and R[:6]==[1]*6 and len(R)-len(TAIL)==6 and L[-len(DEEP):]==DEEP:
            return ('done',tuple(L[:len(L)-len(DEEP)]))
        if q=='A' and len(L)==len(DEEP)+1 and R[0]==0:
            for x in 'm0123':
                if R[1:1+len(Er[x])]==Er[x]:
                    rest=R[1+len(Er[x]):len(R)-len(TAIL)]
                    if R[len(R)-len(TAIL):]==TAIL: return ('pass',x,tuple(rest))
            return ('pass?',tuple(R[:40]))
        if len(L)<=len(DEEP): return ('escL',)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,dd,n=x; R[0]=w
        if dd=='R':
            L.insert(0,R.pop(0))
            if len(R)<len(TAIL): return ('escR',)
        else: R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def stable(e,Z):
    outs=set(outcome(e,Z,D,T) for D in DEEPS for T in TAILS)
    return outs
Zb={'0':[1,1,1,0,0]+[1]*10,'1':[0,1,1,1,0,0,0]+[1]*10,'2':[0,1,1,1,0,0]+[1]*10,'3':[0,0,1,1,1,0,0,0]+[1]*10}
todo=[(k,tuple(v)) for k,v in Zb.items()]; seen={}
while todo:
    name,Z=todo.pop(0)
    if Z in seen: continue
    seen[Z]=name
    for e in 'm012':
        o=stable(e,list(Z))
        print(name,''.join(map(str,Z)),'e',e,'->',[ (x[0],x[1] if len(x)>1 and x[0]=='pass' else '', ''.join(map(str,x[-1])) if len(x)>1 else '') for x in o])
        for x in o:
            if x[0]=='pass': todo.append((name+'>'+x[1]+'('+e+')',x[2]))
