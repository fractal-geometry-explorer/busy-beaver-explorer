import subprocess, sys, re
sys.path.insert(0,'/home/user/t25')
from absrun import *
from parse import tokL, tokR
LC = tuple(tokens('1 1 1 0 (110110)^k+1'))
RF = tuple(tokens('(001001)^k+1 0 0 0 1'))
def runs_abs(word, m):
    """m copies of 3-cell word -> tokens with a fresh var keeping parity, m>=0"""
    if m == 0: return []
    if m == 1: return list(word)
    v = fresh('s')
    if m % 2 == 0: return [Rep(word*2, Lin(v) + 1)]
    return [Rep(word*2, Lin(v) + 1)] + list(word) if m >= 3 else list(word)
def abs_left(L):
    t = tokL(L)   # tokens left to right: 'd','c', or single chars
    out = []
    i = 0
    # group runs
    grp = []
    j = 0
    while j < len(t):
        if t[j] == 'd':
            m = 0; k = j + 1
            while k < len(t) and t[k] == 'c': m += 1; k += 1
            grp.append(('E', m)); j = k
        elif t[j] == 'c':
            m = 0; k = j
            while k < len(t) and t[k] == 'c': m += 1; k += 1
            grp.append(('C', m)); j = k
        else:
            grp.append(('L', t[j])); j += 1
    regs = []
    for g in grp:
        if g[0] == 'E' and g[1] >= 2 and g[1] % 2 == 0:
            if out and isinstance(out[-1], Region) and out[-1].tmpl == LC: continue
            out.append(Region(name='R', tmpl=LC))
        elif g[0] == 'E':
            out += [1, 1, 1, 0] + runs_abs((1, 1, 0), g[1])
        elif g[0] == 'C':
            out += runs_abs((1, 1, 0), g[1])
        else:
            out.append(int(g[1]))
    return [Blank()] + out
def abs_right(R):
    t = tokR(R)
    # group into items: ('b',) ('a',m) or literal chars
    items=[]; j=0
    while j < len(t):
        if t[j]=='a':
            m=0; k=j
            while k<len(t) and t[k]=='a': m+=1; k+=1
            items.append(('a',m)); j=k
        else: items.append((t[j],)); j+=1
    out=[]; i=0
    while i < len(items):
        it=items[i]
        if it[0]=='a' and it[1]>=2 and it[1]%2==0 and i+1<len(items) and items[i+1]==('b',):
            if not (out and isinstance(out[-1], Region) and out[-1].tmpl == RF): out.append(Region(name='R', tmpl=RF))
            i+=2; continue
        if it[0]=='a': out += runs_abs((0,0,1), it[1])
        elif it[0]=='b': out += [0,0,0,1]
        else: out.append(int(it[0]))
        i+=1
    return out + [Blank()]
def start_at(step):
    o = subprocess.run(['/home/user/t25/snap', str(step)], capture_output=True, text=True).stdout.split()
    st = o[1]; L, R = o[3].split('|'); R = R.rstrip('0')
    return Config(abs_left(L), STATES.index(st), abs_right(R))
if __name__ == '__main__':
    c = start_at(int(sys.argv[1]))
    print(c)
