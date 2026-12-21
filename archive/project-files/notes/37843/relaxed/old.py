import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import norm, show
def old(g):
    c=''
    for t in g:
        if t in ('^','$'): continue
        if t=='E': c+='01'*6
        elif t=='O': c+='01'*5
        elif type(t) is int: c+='01'*t
        else: c+=t[1:]
    toks=[]; i=0
    while i<len(c):
        if c[i:i+2]=='01': toks.append([1]); i+=2
        else: toks.append(int(c[i])); i+=1
    s=show(norm(toks))
    return ('^ ' if g[0]=='^' else '... ')+s+(' $' if g[-1]=='$' else ' ...')
