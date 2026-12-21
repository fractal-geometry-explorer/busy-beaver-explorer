import sys, random, copy, collections
gs=[int(x) for x in sys.argv[1].split(',')]; MAXMAC=int(float(sys.argv[2]))
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
EV=[]
def LOG():
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    if tp!='L': EV.append(('TP',tp,len(word)+1))
    if R and R[-1][0]==0 and R[-1][1]<=8 and len(R)>1 and R[-2][0]==1:
        EV.append((len(word)+1,''.join(N[x] for x in word)+'|'+N[d0],tuple(R[-1]),tuple(R[-2])))
exec(src)
for g in gs:
    W=[[0,g],[1,6],[0,7],[1,6]]+TAIL
    L=copy.deepcopy(L0); s,h=s0,h0
    R=[list(x) for x in (SEED+W)][::-1]
    EV.clear(); res=[]
    for rr in range(3):
        r=step_until_restart(MAXMAC,3); res.append(r)
        if r[0]!='restart': break
        same_left = L==L0 and (s,h)==(s0,h0)
        res.append(('L=' if same_left else 'Ldiff', parseW(R[::-1])[1]))
    ev=[e for e in EV if e[0]=='TP' or (isinstance(e[0],int) and e[0]<=6 and not e[1].startswith('11'))]
    print(g,res,ev[:12],flush=True)
