import sys,subprocess,re
from build import *
from build2 import *
k=int(sys.argv[1]); n=int(sys.argv[2]); K=int(sys.argv[3]); M=sys.argv[4]; files=sys.argv[5:]
GL=set(); GR=set(); CL=set(); CR=set()
rw={nm:w[::-1] for nm,w in WORDS.items()}
def addL(s):
    global GL,CL
    GL|=grams(collapse(toks(s.lstrip('0'),WORDS)),k); CL|=cgrams(s,n)
def addR(s):
    global GR,CR
    GR|=grams(collapse(toks(s.lstrip('0'),rw)),k); CR|=cgrams(s,n)
for fn in files:
    for line in open(fn):
        i,s,h,t=line.split(); h=int(h)
        addL(t[:max(0,h-K)]); addR(t[h+K+1:][::-1])
def reps(trans,start):
    rep={start:''}; Q=[start]
    while Q:
        s=Q.pop(0)
        for ch in (0,1):
            t=trans[s][ch]
            if t>=0 and t not in rep: rep[t]=rep[s]+str(ch); Q.append(t)
    return rep
for it in range(2000):
    L=build_dfa2(WORDS,GL,k,CL,n); R=build_dfa2(rw,GR,k,CR,n); L,ls=minimize(L); R,rs=minimize(R)
    write('L.dfa',L,ls); write('R.dfa',R,rs)
    out=subprocess.run(['./dfa_ctl_multi',M,str(K),'L.dfa','R.dfa','200000','30000000'],capture_output=True,text=True).stdout
    lines=out.strip().split('\n')
    status=[l for l in lines if l.startswith(('HALT','VIOLATIONS','CLOSED','LIMIT','seed'))]
    st0=[l for l in status if not l.startswith('seed')]
    print(it,len(GL),len(GR),len(CL),len(CR),len(L),len(R),status[-1][:60],flush=True)
    if not st0 or not st0[0].startswith('VIOL'): print(out[-3500:]); break
    vs=set(l for l in lines if l.startswith(('VL ','VR ')))
    repL=reps(L,ls); repR=reps(R,rs)
    for v in vs:
        side,stt,ch=v.split()
        if side=='VL': addL(repL[int(stt)]+ch)
        else: addR(repR[int(stt)]+ch)
    print('   added from',len(vs),'violations',flush=True)
