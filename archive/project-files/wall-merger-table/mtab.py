"""Merger table: 0^inf D> (1000)^(x+3) W1 (1000)^g W2 (1000)^h W3 (1000)^(z+H) R  with h concrete or symbolic."""
import sys, re, itertools, os
sys.path.insert(0, '/home/user/bbe/tools/py')
from bbtools import symtm
from bbtools.machine import Machine, STATES
P = ['1001', '1001100', '100110', '10011', '10010', '0']
D = STATES.index('D'); E_ = STATES.index('E')
def tstr(toks):
    out = []
    for t in toks:
        if isinstance(t, symtm.Rep): out.append(''.join(map(str, t.word)) * 3)
        elif isinstance(t, symtm.Ctx): out.append('R')
        elif isinstance(t, symtm.Blank): out.append('Z')
        else: out.append(str(t))
    return ''.join(out)
WALL = '(?:10011|10010|1001100|100110|1001|0)'
STD = re.compile(r'^(?:1000)+(?:' + WALL + r'(?:1000)+)*' + WALL + r'?(?:1000)*R$')
def sample(x): return (not x.steps.is_zero()) and x.state == D and len(x.left) == 1 and isinstance(x.left[0], symtm.Blank) and x.right and x.right[0] == 1
def sweeps(m, c, n):
    hist=[]
    for i in range(n):
        try:
            c = symtm.run(m, c, sample, max_moves=40000, rotate=True)
        except symtm.Halted: return 'HALT', i, hist
        except symtm.TouchContext: return 'TOUCH', i, hist
        except Exception as e: return type(e).__name__, i, hist
        s = tstr(c.right); hist.append(s)
        c = symtm.Config(c.left, c.state, c.right, 0)
        if STD.match(s): return 'STD', i, hist
    return 'LIMIT', n, hist
if __name__ == '__main__':
    m = Machine.parse(sys.argv[1]); hs = sys.argv[2].split(','); gaps=[int(v) for v in sys.argv[3].split(',')]
    from collections import Counter
    for h in hs:
        cnt=Counter(); bad=[]
        for g in gaps:
          for p, q, r in itertools.product(range(6), range(6), range(6)):
            hh = ('1000 '*int(h)) if not h.startswith('s') else ('1000 '*int(h[1:]) + '(1000)^y ')
            s = f"0^inf D> 1000 1000 1000 (1000)^x {P[p]} {'1000 ' * g}{P[q]} {hh}{P[r]} 1000 1000 1000 1000 1000 1000 (1000)^z 1001 1000 1000 1000 1000 1000 1000 (1000)^u R"
            res = sweeps(m, symtm.Config.parse(s), 200)
            cnt[res[0]]+=1
            if res[0]!='STD': bad.append((P[p],g,P[q],h,P[r],res[0],res[1]))
        print('h=',h,dict(cnt), flush=True)
        for b in bad[:12]: print('   ',*b)
