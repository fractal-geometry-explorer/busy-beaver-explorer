import sys,re
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import seqtm, symtm
from bbtools.machine import Machine
M=sys.argv[1]; m=Machine.parse(M); start=sys.argv[2]; N=int(sys.argv[3])
env={'x':50,'c':60,'b':70,'u':40,'d':0}
lists={'ts':[100,130,170]}
def conc(toks,side):
    out=''
    for t in toks:
        if isinstance(t,int): out+=str(t)
        elif isinstance(t,symtm.Rep): out+=''.join(map(str,t.word))*t.n.subs(env)
        elif isinstance(t,seqtm.Seq):
            vals=lists[t.name]
            if t.rev: vals=vals[::-1] if side=='l' else vals[::-1]
            for v in (vals if not t.rev else vals):
                e=dict(env); e[t.params[0]]=v
                for x in t.elem:
                    if isinstance(x,int): out+=str(x)
                    else: out+=''.join(map(str,x.word))*x.n.subs(e)
        elif isinstance(t,symtm.Blank): out+='|'
    return out
def tok(s):
    o=[];last=0
    for mm in re.finditer('(?:111010){2,}',s):
        if mm.start()>last: o.append(s[last:mm.start()])
        o.append('R'); last=mm.end()
    o.append(s[last:]); return ' '.join(o)
cfg=seqtm.parse(start)
st0=tok(conc(cfg.right,'r')); print('start',st0[:200])
for t in range(N):
    first=[True]
    def stop(c):
        if first[0]: first[0]=False; return False
        return len(c.left)==1 and isinstance(c.left[0],symtm.Blank)
    try: cfg=seqtm.run(m,cfg,stop,max_moves=5000)
    except Exception as e: print('FAIL',t,type(e).__name__); break
    s=conc(cfg.left,'l')+'^'+conc(cfg.right,'r')
    r=conc(cfg.right,'r'); tk=tok(r)
    print(t,symtm.STATES[cfg.state], tk[:40], "...", r[-40:])
    cfg.steps=symtm.lin(0)
