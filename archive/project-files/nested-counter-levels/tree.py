import sys, os
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools import symtm
from bbtools.symtm import Rep, Lin, Blank, Ctx, Config
from bbtools.machine import Machine, STATES
MS={'c2':('1LB0RD_1LC0LF_1RA1LF_0RA0LE_1RD---_0LA0LD','D'),'c1':('1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB','B')}
which=sys.argv[1]; chainkind=sys.argv[2]; MAXD=int(sys.argv[3]) if len(sys.argv)>3 else 16
m=Machine.parse(MS[which][0]); Q=STATES.index(MS[which][1])
def lits(s): return [int(c) for c in s]
RUN=(1,0,0,0)
def sample(c):
    if c.steps.is_zero() or c.state!=Q: return False
    r=symtm.canon(c.right)
    if r!=[Blank()] and r!=[0,Blank()]: return False
    # need literal 100 at end of left
    l=c.left[-3:]
    return l==[1,0,0]
def chain():
    if chainkind=='none': return []
    if chainkind=='T0': return lits('100000')
    if chainkind=='Tn': return [Rep(RUN,Lin('c')+1)]+lits('100000')
    if chainkind=='TnTn': return [Rep(RUN,Lin('c')+1)]+lits('100000')+[Rep(RUN,Lin('d')+1)]+lits('100000')
def build(pre,w):
    return Config([pre]+lits(w)+chain()+[Rep(RUN,Lin('L')+1)]+lits('100'),Q,[Blank()])
def show(toks):
    out=[]
    for t in toks:
        if isinstance(t,int): out.append(str(t))
        elif isinstance(t,Rep): out.append(' (%s)^%s '%(''.join(map(str,t.word)),t.n))
        elif isinstance(t,Blank): out.append('B|')
        elif isinstance(t,Ctx): out.append('..|')
    return ''.join(out)
res={}
def go(w):
    for pre in (Ctx('L'),Blank()):
        if isinstance(pre,Blank) and w.startswith('0'): continue
        c=build(pre,w)
        tag=('B|' if isinstance(pre,Blank) else '..|')+w
        try:
            c=symtm.run(m,c,sample,max_moves=20000,rotate=True)
            res[tag]=('ok',show(symtm.canon(c.left)),str(c.steps))
        except symtm.TouchContext:
            if len(w)>=MAXD: res[tag]=('DEEP',)
            else:
                go('0'+w); go('1'+w)
        except symtm.Halted as e: res[tag]=('HALT',str(e)[:60])
        except symtm.NeedSplit as e: res[tag]=('SPLIT',str(e)[:60])
        except RuntimeError as e: res[tag]=('LIMIT',str(e)[:60])
go('')
for k,v in sorted(res.items(), key=lambda kv:(kv[0][::-1])): print(k.rjust(MAXD+4),' => ',*v)
import collections
print(collections.Counter(v[0] for v in res.values()))
