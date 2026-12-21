# left pass of a carry: signals (state, processed-level tokens) crossing converted levels Z0/Z1 leftwards
import re,sys
from sx import explore
Z={'Z0':'0 (001)^a+1 0 0 1 0','Z1':'1 0 (010)^a+1 0 1 0 0 1 0'}
def ren(s,old,new): return re.sub(r'\b%s\b'%old,new,s)
def tokstr(cfg_right):  # list of tokens -> string
    return ' '.join(str(t) for t in cfg_right)
start=('C','1 1 0 1 1 (011)^c 0 1 1 0 1 1')   # after a tick of level (c+1, b+2) [rest (100)^b folded into R]
work=[start]; seen={}
while work:
    sig=work.pop()
    if sig in seen: continue
    S,stuff=sig; seen[sig]=[]
    for zn,zs in Z.items():
        st='L %s %s> %s R'%(zs,S,ren(stuff,'a','c'))
        kind,msg,cfg=explore(st)
        right=tokstr(cfg.right)
        res=(zn,kind,msg,str(cfg))
        seen[sig].append(res)
        print('SIG',S,'|',stuff,'| left',zn,'=>',kind,msg,'|',cfg)
        if kind=='TouchContext' and msg=='L':
            # split: processed left level = tokens up to where the c-level stuff starts
            m=right
            # find the processed old level: everything containing var c or after; we cut at first token containing 'c'
            toks=m.split()
            # new stuff = tokens before the first token mentioning c, but the literal cells right before it may belong to either; keep all tokens that do not mention c up to the first that does
            idx=next((i for i,t in enumerate(toks) if re.search(r'\bc\b',t)),len(toks))
            new=' '.join(toks[:idx])
            print('    final(right level):',' '.join(toks[idx:]))
            work.append((cfg_state:=str(cfg).split()[1][0], new))
    if len(seen)>30: print('too many'); break
