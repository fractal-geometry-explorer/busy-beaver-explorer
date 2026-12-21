import re,sys
from sx import explore
LEFT={'Z0':'0 (001)^a+1 0 0 1 0','Z1':'1 0 (010)^a+1 0 1 0 0 1 0','Z0e':'0 0','Z1e':'1 0 0 1 0'}
def subst(s,var,val):
    # val: 0 or 'v+1'
    def f(m):
        e=m.group(1)
        mm=re.fullmatch(r'%s(\+(\d+))?'%var,e)
        if not mm: return m.group(0)
        k=int(mm.group(2) or 0)
        if val==0:
            return '^%d'%k if k else '^0'
        return '^%s+%d'%(var,k+1)
    return re.sub(r'\^([a-z0-9+]+)',f,s)
def expand0(s):
    # (w)^0 -> nothing, (w)^k const -> literal
    def f(m):
        w,k=m.group(1),int(m.group(2))
        return ' '.join(list(w)*k)
    s=re.sub(r'\((\d+)\)\^(\d+)\b(?!\+)',f,s)
    return ' '.join(s.split())
def ren(s,old,new): return re.sub(r'\b%s\b'%old,new,s)
def runsplit(st,depth=0):
    kind,msg,cfg=explore(st)
    if kind=='NeedSplit' and depth<4:
        var=re.search(r'\^([a-z])',msg).group(1)
        return runsplit(expand0(subst(st,var,0)),depth+1)+runsplit(subst(st,var,'+1'),depth+1)
    return [(st,kind,msg,cfg)]
starts=[('C','1 1 0 1 1 (011)^c 0 1 1 0 1 1'),('C','1 1 0 1 1 0 1 1')]
work=list(starts); seen={}; outs=[]
while work:
    sig=work.pop()
    if sig in seen: continue
    seen[sig]=1
    S,stuff=sig
    for zn,zs in LEFT.items():
        st='L %s %s> %s R'%(zs,S,ren(ren(stuff,'c','d'),'a','c'))
        for st2,kind,msg,cfg in runsplit(st):
            right=' '.join(str(t) for t in cfg.right)
            print('SIG %s | %s | %s =>'%(S,stuff,zn),kind,msg,'|',cfg)
            if kind=='TouchContext' and msg=='L':
                toks=right.split()
                idx=next((i for i,t in enumerate(toks) if re.search(r'\bd\b',t)),len(toks))
                new=' '.join(toks[:idx])
                work.append((str(cfg).split()[1][0], new))
            else:
                outs.append((sig,zn,st2,kind,msg,str(cfg)))
    if len(seen)>60: print('too many'); break
print('signals',len(seen),'failures',len(outs))
for o in outs: print('FAIL',o)
