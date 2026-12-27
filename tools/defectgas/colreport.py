# Prints, for one machine, the collision table and halting windows as Markdown (for its README) from
# holdouts/MACHINE/collisions.txt and coltree.py.   usage: python3 tools/defectgas/colreport.py MACHINE [--json]
import sys,os,re,json
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
import coltree
S='ABCDEF'
def load(M):
    d=os.path.join(HERE,'..','..','holdouts',M)
    rules=[];cols=[];head='';growth=[]
    for line in open(os.path.join(d,'collisions.txt')):
        line=line.rstrip('\n')
        if line.startswith('# steps'): head=line;continue
        m=re.match(r'# by step (\d+): (\d+) kinds',line)
        if m: growth.append((int(m.group(1)),int(m.group(2))));continue
        m=re.match(r'# rule ([A-F]) ([<>]) ([01]+) -> ([01]+)  \((\d+) steps\) used (\d+)',line)
        if m: rules.append((m.group(1),m.group(2),m.group(3),m.group(4),int(m.group(5)),int(m.group(6))));continue
        if line.startswith('#') or not line: continue
        cnt,first,key=line.split('\t')
        m=re.match(r'^([.<>]) (END )?(\S+) -> (\S+) ([.<>])$',key)
        cols.append((int(cnt),int(first),m.group(1),bool(m.group(2)),m.group(3),m.group(4),m.group(5)))
    m=re.match(r'# steps (\d+) travel (\d+) \(([\d.]+)\) collisions (\d+) distinct (\d+)',head)
    info=dict(steps=int(m.group(1)),travel=int(m.group(2)),ncol=int(m.group(4)),kinds=int(m.group(5)),growth=growth)
    return rules,cols,info
def tree(M):
    T=coltree.parse(M);rr=coltree.find_rules(T,12);TR=coltree.tries(rr)
    hw=[];n={}
    for s in range(6):
        if not any((s,d) in rr for d in (1,-1)): continue
        for kind,init,tape,p,st,steps,dd in coltree.enumerate_state(T,TR,s):
            n[kind]=n.get(kind,0)+1
            if kind=='halt': hw.append((coltree.show(init,0,s),steps))
    return hw,n
if __name__=='__main__':
    M=sys.argv[1];rules,cols,info=load(M);hw,n=tree(M)
    if '--json' in sys.argv:
        print(json.dumps(dict(rules=rules,cols=cols,info=info,halt=hw,cases=n)));sys.exit()
    dn={'>':'right','<':'left','.':'start'}
    print(f"Census of {info['steps']:,} steps from blank tape: {info['travel']/info['steps']*100:.3f}% of the steps are travel, "
          f"{info['ncol']:,} collisions of {info['kinds']} kinds. Kinds seen by step: "+', '.join(f"{k} by {s:.0e}".replace('e+0','e').replace('e+','e') for s,k in info['growth'])+'.\n')
    print('| shift rule | steps a copy | copies crossed |\n|---|---|---|')
    for s,d,w,o,st,u in sorted(rules,key=lambda r:-r[5]):
        print(f"| `{s}> {w}` → `{o} {s}>` | {st} | {u:,} |" if d=='>' else f"| `{w} <{s}` → `<{s} {o}` | {st} | {u:,} |")
    print('\n| collision | arrives moving | leaves moving | times | first at step |\n|---|---|---|---|---|')
    for cnt,first,din,end,a,b,dout in cols:
        print(f"| `{a}` → `{b}`{' (tape end)' if end else ''} | {dn[din]} | {dn[dout]} | {cnt:,} | {first:,} |")
    print(f"\nExit analysis: {n.get('col',0)} possible collisions, {n.get('halt',0)} halting windows, {n.get('open',0)} unresolved cases.\n")
    print('Halting windows: '+', '.join(f"`{w}` ({k} steps)" for w,k in hw)+'.')
