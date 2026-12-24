# prefix_rule.py RULESFILE: for each rule printed by epi_rules.py, finds the shortest prefix of the tape (edge side)
# on which the episode runs without ever looking beyond it; the rule then holds whatever follows.
import sys,re,os,ast
from symload import *
M=os.environ.get('M','1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA')
T=parse(M)
def plin(t):
    e=Lin(0)
    for sg,num,var in re.findall(r"([+-]?)(\d*)([a-z]\w*'*)?",t):
        if not num and not var: continue
        a=int(num) if num else 1
        if sg=='-': a=-a
        e=e+(Lin(0,{var:a}) if var else Lin(a))
    return e
def psegs(line):
    segs=[]
    for tok in line.split():
        m=re.match(r'\((\d+)\)\^(.+)$',tok)
        if m: segs.append(['B',m.group(1),INF if m.group(2)=='inf' else plin(m.group(2))])
        else: segs.append(['L',tok])
    return segs
def showsegs(segs):
    return ' '.join(g[1] if g[0]=='L' else '(%s)^%s'%(g[1],'inf' if g[2] is INF else g[2]) for g in segs)
def isstart(sim,side):
    if not (side<0 and sim.segs[sim.si-1][0]=='B' and sim.segs[sim.si-1][2] is INF and sim.st==4): return False
    for g in sim.segs:
        if g[0]=='B' and g[2] is not INF and len(g[1])!=23:
            x=lin(g[2])
            if x.isconst() and 4<x.k<100: return False
    return True
def run_prefix(frm,wit,j):
    segs=[list(g) for g in frm[:j]]
    s=Sim(T,segs,1,-1,4); s.wit=dict(wit); s.lb={v:0 for v in wit}; s.start=[list(g) for g in segs]
    for v in list(s.wit):
        if not any(g[0]=='B' and g[2] is not INF and v in lin(g[2]).c for g in segs): del s.wit[v]; del s.lb[v]
    s.unroll(-1)
    try: r=s.run(maxsteps=int(os.environ.get("PMAX","2000000")),stop=isstart)
    except Fail as e: return None
    except Halt: return 'HALT'
    return s if r=='stop' else None
if __name__=='__main__':
    rules=[];cur=None
    for l in open(sys.argv[1]):
        if l.startswith('RULE'): cur={'n':int(l.split()[1])}; rules.append(cur)
        elif cur is not None:
            t=l.strip()
            for key in ('FROM','TO','IF','REAL'):
                if t.startswith(key): cur[key]=t[len(key):].strip()
    seen=set()
    for r in rules:
        if 'REAL' not in r: continue
        frm=psegs(r['FROM']); wit=ast.literal_eval(r['REAL'])
        for j in range(3,len(frm)+1):
            if frm[j-1][0]!='B': continue
            s=run_prefix(frm,wit,j)
            if s is None: continue
            if s=='HALT': print(r['n'],'HALT?'); break
            key=(showsegs(s.start[1:]),)
            new='' if key in seen else 'NEW'
            seen.add(key)
            print('%d %s prefix %d of %d segments'%(r['n'],new,j,len(frm)))
            if new:
                print('  FROM',showsegs(s.start[1:])); print('  TO  ',showsegs(s.segs[1:]))
                print('  IF  ',' '.join('%s>=%d'%(v,x) for v,x in sorted(s.lb.items()) if x),' '.join('%s<=%d'%(v,x) for v,x in sorted(s.ub.items())),' '.join('%r>=%d'%(c,m) for c,m in s.cons),'|',' ; '.join(x.strip() for x in s.sublog))
            break
        else: print(r['n'],'needs the whole tape')
        sys.stdout.flush()
