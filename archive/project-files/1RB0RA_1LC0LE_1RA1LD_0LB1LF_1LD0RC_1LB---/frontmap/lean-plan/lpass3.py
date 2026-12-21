import re,sys
from lpass2 import LEFT,runsplit,ren
def canon_vars(s,names):
    vs=[]
    for m in re.finditer(r'\^([a-z])',s):
        if m.group(1) not in vs: vs.append(m.group(1))
    assert len(vs)<=len(names),s
    tmp=s
    for i,v in enumerate(vs): tmp=re.sub(r'\^%s\b'%v,'^#%d'%i,tmp)
    for i in range(len(vs)): tmp=tmp.replace('^#%d'%i,'^'+names[i])
    return tmp
def split_changed(inp_right, out_right):
    a=inp_right.split(); b=out_right.split()
    k=0
    while k<min(len(a),len(b)) and a[-1-k]==b[-1-k]: k+=1
    return ' '.join(b[:len(b)-k]), ' '.join(b[len(b)-k:])
starts=[('C','1 1 0 1 1 (011)^c 0 1 1 0 1 1'),('C','1 1 0 1 1 0 1 1')]
starts=[(S,canon_vars(x,['p','q','r','s'])) for S,x in starts]
work=list(starts); seen={}; fails=[]; trans=[]
while work:
    sig=work.pop()
    if sig in seen: continue
    seen[sig]=1
    S,stuff=sig
    for zn,zs in LEFT.items():
        rstuff=canon_vars(stuff,['c','d','e','f'])
        st='L %s %s> %s R'%(zs,S,rstuff)
        for st2,kind,msg,cfg in runsplit(st):
            right=' '.join(str(t) for t in cfg.right)
            inp=st2.split('> ',1)[1]
            if kind=='TouchContext' and msg=='L':
                ch,un=split_changed(inp,right)
                # changed part may still mention c: then keep it all but rename c away? keep as is (c becomes part of signal)
                ch2=canon_vars(ch,['p','q','r','s'])
                nS=str(cfg).split()[1][0]
                trans.append((S,stuff,zn,nS,ch,un))
                work.append((nS,ch2 if not re.search(r'\bd\b',ch2) else ch2))
            else:
                fails.append((S,stuff,zn,kind,msg,str(cfg)))
    if len(seen)>60: print('too many'); break
for t in trans: print('T',t[0],'|',t[1],'|',t[2],'->',t[3],'|',t[4],'  ||unchanged:',t[5][:40])
print('signals',len(seen),'fails',len(fails))
for f in fails: print('F',f)
