# M2: parse tape into separators+numbers; print when structure changes (number count / marker pos)
import sys,re
def parse(tape):
    toks=re.findall(r'\(01\)\^(\d+)|([01A-F]+)',tape)
    out=[]
    for n,lit in toks:
        if n: out.append(int(n))
        else: out.append(lit)
    return out
prev=None;prevkey=None;skip=int(sys.argv[1]) if len(sys.argv)>1 else 0
for line in sys.stdin:
    if '|' not in line: print(line.strip());continue
    t,tape=line.split('|',1)
    if not tape.strip().endswith('0F0'): continue
    L=parse(tape)
    key=tuple(x if isinstance(x,str) else '#' for x in L)
    key=tuple(('M' if k in('00','10') else k) for k in key)
    if key!=prevkey:
        if prev: print('  ',prev[0],' '.join(map(str,prev[1][skip:])))
        print('->',t.split()[0],' '.join(map(str,L[skip:])))
    prevkey=key;prev=(t.split()[0],L)
