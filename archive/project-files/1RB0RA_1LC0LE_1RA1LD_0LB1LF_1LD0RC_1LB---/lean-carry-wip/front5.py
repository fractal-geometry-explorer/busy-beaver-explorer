import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, ProofError
from front2 import pre
M='1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---'
sig={'C':("C> 1 F","1 F"), 'Bv':("B> 1 0 (100)^n+1 F","(110)^2 1 1 (100)^n F"), 'Bz':("B> 0 0 (100)^n+6 F","(110)^6 1 1 (100)^n+1 F")}
def cfg(p,front,T): return f"0^inf C> 0 1 0 (110)^{p} 1 1 1 1 {front} {T}"
def cfgOne(p,X,T): return f"0^inf C> 0 1 0 (110)^{p}+1 1 0 1 1 1 1 (100)^{X} {T}"
def lv0(y): return f"1 1 1 0 0 (100)^{y}"
out={}
for r in (0,1,2):
  for s,(st,fin) in sig.items():
    if r==2: tgt=cfg('p+2',lv0('x+4'),fin)
    elif r==0: tgt=cfg('p+2',lv0('x+2'),fin) if s=='C' else cfgOne('p','x+2',fin)
    else: tgt=cfgOne('p','x+4',fin) if s=='C' else cfg('p+2',lv0('x+2'),fin)
    try:
        txt,f=prove(M,f"post{r}{s}",pre[r]+" "+st,tgt,rotate=True,count_first=True,max_seg=40)
        print(r,s,'OK',f.steps); out[(r,s)]=txt
    except ProofError as e: print(r,s,'FAIL',str(e)[:300])
import pickle; pickle.dump(out,open('post.pkl','wb'))
