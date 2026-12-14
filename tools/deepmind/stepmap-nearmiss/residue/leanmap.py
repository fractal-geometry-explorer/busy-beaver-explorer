"""Parse a DeepMind segmented step map (subset of Lean) into rule tables."""
import re
def split_top(s, sep=','):
    out=[];d=0;cur=''
    for ch in s:
        if ch in '([': d+=1
        if ch in ')]': d-=1
        if ch==sep and d==0: out.append(cur.strip()); cur=''
        else: cur+=ch
    out.append(cur.strip()); return out
def strip_paren(s):
    s=s.strip()
    while s.startswith('(') and s.endswith(')'):
        d=0;ok=True
        for i,ch in enumerate(s):
            if ch=='(': d+=1
            if ch==')': d-=1
            if d==0 and i<len(s)-1: ok=False;break
        if ok: s=s[1:-1].strip()
        else: break
    return s
def parse_elem(s):
    s=strip_paren(s)
    if re.fullmatch(r'\d+',s): return ('lit',int(s))
    if s.startswith('.'): return ('lit',s[1:])
    if s=='_': return ('any',)
    m=re.fullmatch(r'(\w+)\s*\+\s*(\d+)',s)
    if m: return ('var',m.group(1),int(m.group(2)))
    if re.fullmatch(r"[a-z]\w*'?",s): return ('var',s,0)
    raise ValueError('elem '+s)
def parse_list(s):
    """returns (elems, tail) tail: ('nil',) | ('var',name) | ('any',) | ('app',fn,args)"""
    s=strip_paren(s)
    parts=split_top(s,'§') # dummy
    # split on top-level '::'
    toks=[];d=0;cur='';i=0
    while i<len(s):
        ch=s[i]
        if ch in '([': d+=1
        if ch in ')]': d-=1
        if d==0 and s[i:i+2]=='::': toks.append(cur.strip()); cur=''; i+=2; continue
        cur+=ch; i+=1
    toks.append(cur.strip())
    elems=[parse_elem(t) for t in toks[:-1]]
    last=strip_paren(toks[-1])
    if last.startswith('['):
        inner=last[1:-1].strip()
        if inner: elems+= [parse_elem(x) for x in split_top(inner)]
        return elems,('nil',)
    if last=='_': return elems,('any',)
    m=re.fullmatch(r'(\w+)\s*\^\s*(.+)',last)
    if re.fullmatch(r"[A-Z]\w*'?",last): return elems,('var',last)
    raise ValueError('list '+s)
def parse(path):
    src=open(path).read()
    funcs={}
    for m in re.finditer(r'^def (\w+[₀]?) :([^\n]*)\n((?:  \|[^\n]*\n)+)',src,re.M):
        name=m.group(1); arms=[]
        for line in m.group(3).splitlines():
            line=line.strip()[1:].strip()
            lhs,rhs=line.split('=>')
            arms.append((split_top(lhs.strip()),rhs.strip()))
        funcs[name]=arms
    return funcs,src
if __name__=='__main__':
    import sys
    f,_=parse(sys.argv[1])
    for k,v in f.items(): print(k,len(v)); [print('   ',a) for a in v[:3]]
