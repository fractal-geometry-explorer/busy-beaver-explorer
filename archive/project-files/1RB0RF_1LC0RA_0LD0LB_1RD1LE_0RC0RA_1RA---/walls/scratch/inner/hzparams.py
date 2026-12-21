import re
HM=re.compile(r'((?:10)*)1100((?:10)*)((?:01)*)0100101$')
def expand(s, env):
    out=[]
    for tok in re.findall(r'\(\d+\)\^[a-z0-9+]+|\S+', s):
        mm=re.match(r'\((\d+)\)\^([a-z]+)(?:\+(\d+))?$|\((\d+)\)\^(\d+)$',tok)
        if tok.startswith('('):
            w,expr=tok[1:].split(')^')
            parts=expr.split('+'); n=sum(env.get(p,0) if p.isalpha() else int(p) for p in parts)
            out.append(w*n)
        elif tok in '01': out.append(tok)
    return ''.join(out)
def params(left, env):
    s=expand(left, env); mm=HM.search(s)
    return (len(mm.group(1))//2, len(mm.group(2))//2, len(mm.group(3))//2) if mm else None
