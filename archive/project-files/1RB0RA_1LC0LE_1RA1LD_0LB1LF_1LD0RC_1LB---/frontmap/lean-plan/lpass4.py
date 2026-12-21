import re,sys
from lpass2 import LEFT,runsplit
W=int(sys.argv[1]) if len(sys.argv)>1 else 2
def vars_of(s): 
    vs=[]
    for m in re.finditer(r'\^([a-z])',s):
        if m.group(1) not in vs: vs.append(m.group(1))
    return vs
def rename(toks,names):
    s=' '.join(t for t,g in toks); vs=vars_of(s); mp={v:names[i] for i,v in enumerate(vs)}
    out=[]
    for t,g in toks:
        t2=re.sub(r'\^([a-z])',lambda m:'^#'+mp[m.group(1)],t).replace('#','')
        out.append((t2,g))
    return out
def key(S,toks):
    gs=sorted(set(g for t,g in toks)); gm={g:i for i,g in enumerate(gs)}
    return (S,tuple((t,gm[g]) for t,g in rename(toks,list('pqrstu'))))
start_stuffs=[('C',[(t,0) for t in '1 1 0 1 1 (011)^p 0 1 1 0 1 1'.split()]),('C',[(t,0) for t in '1 1 0 1 1 0 1 1'.split()])]
work=[key(S,t) for S,t in start_stuffs]; seen=set(); fails=[]; ntrans=0; trans=[]
while work:
    k=work.pop()
    if k in seen: continue
    seen.add(k); S,toks=k
    toks=rename(list(toks),list('cdefgh'))
    inp=' '.join(t for t,g in toks)
    for zn,zs in LEFT.items():
        st='L %s %s> %s R'%(zs,S,inp)
        for st2,kind,msg,cfg in runsplit(st):
            if not(kind=='TouchContext' and msg=='L'):
                fails.append((k,zn,kind,msg,str(cfg))); continue
            out=[str(t) for t in cfg.right][:-1]   # drop R
            # input tokens after split substitutions:
            itoks=st2.split('> ',1)[1].split()[:-1]
            # align unchanged suffix; gens of itoks: if lengths equal to toks use them, else unknown -> treat all as gen max
            if len(itoks)==len(toks): igen=[g for t,g in toks]
            else: igen=[max(g for t,g in toks)]*len(itoks)
            n=0
            while n<min(len(out),len(itoks)) and out[-1-n]==itoks[-1-n]: n+=1
            newg=max(g for t,g in toks)+1
            res=[(t,newg) for t in out[:len(out)-n]]+[(itoks[len(itoks)-n+i],igen[len(itoks)-n+i]) for i in range(n)]
            keep=[x for x in res if x[1]>newg-W]
            # keep only a contiguous prefix
            kp=[]
            for x in res:
                if x[1]>newg-W: kp.append(x)
                else: break
            nS=str(cfg).split()[1][0]
            trans.append((k,zn,nS,kp,res[len(kp):]))
            work.append(key(nS,kp))
    if len(seen)>200: print('too many'); break
print('W',W,'signals',len(seen),'transitions',len(trans),'fails',len(fails))
for f in fails[:12]: print('F',f[0][0],' '.join(t for t,g in f[0][1])[:80],'|',f[1],f[2],f[3],'|',f[4][:120])
import pickle; pickle.dump((seen,trans,fails),open('lp4_%d.pkl'%W,'wb'))
