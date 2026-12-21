"""Parse the data parts of DeepMind's M_1RB1RE_..._0LD1RA.lean (words, macros, scans, cfgs, chunks) into Python."""
import re
TOK=re.compile(r'\s*(⟨|⟩|\[|\]|\(|\)|,|\.?[A-Za-z_][A-Za-z_0-9]*|\d+)')
def tokenize(s):
    pos=0; out=[]
    s=s.strip()
    while pos<len(s):
        m=TOK.match(s,pos)
        if not m: raise ValueError(s[pos:pos+40])
        out.append(m.group(1)); pos=m.end()
        while pos<len(s) and s[pos].isspace(): pos+=1
    return out
class P:
    def __init__(s,toks,env): s.t=toks; s.i=0; s.env=env
    def peek(s): return s.t[s.i] if s.i<len(s.t) else None
    def next(s): x=s.t[s.i]; s.i+=1; return x
    def elem(s):  # atom+ until , ] ) ⟩
        atoms=[]
        while s.peek() not in (',',']',')','⟩',None): atoms.append(s.atom())
        if len(atoms)==1: return atoms[0]
        return ('app',atoms[0],atoms[1:])
    def seq(s,close):
        items=[]
        if s.peek()==close: s.next(); return items
        while True:
            if s.peek()==close: s.next(); return items
            items.append(s.elem()); x=s.next()
            if x==close: return items
            assert x==',',x
    def atom(s):
        x=s.next()
        if x=='[': return s.seq(']')
        if x=='(' : return tuple(s.seq(')'))
        if x=='⟨': return ('ang',s.seq('⟩'))
        if x.isdigit(): return int(x)
        return s.env(x)
STATES={'A':0,'B':1,'C':2,'D':3,'E':4,'F':5}
def env(words):
    def e(x):
        if x=='O': return 0
        if x=='I': return 1
        if x in STATES: return STATES[x]
        if x in ('.left','.right'): return x[1].upper()
        m=re.fullmatch(r'w(\d+)',x)
        if m: return tuple(words[int(m.group(1))])
        m=re.fullmatch(r'\.(m|s|D)(\d+)',x)
        if m: return int(m.group(2))
        if x.startswith('.'): return x[1:]   # command names
        raise ValueError(x)
    return e
def parse_value(s,words):
    p=P(tokenize(s),env(words)); v=p.elem(); return v
def load(path):
    src=open(path).read()
    words={}
    for m in re.finditer(r'^abbrev w(\d+) : List \(Fin 2\) := (\[.*\])$',src,re.M):
        words[int(m.group(1))]=[1 if c=='I' else 0 for c in re.findall(r'[OI]',m.group(2))]
    def body(name):
        m=re.search(r'^def '+name+r' :[^=]*:= ?(.*?)$',src,re.M); return m.group(1)
    macros={}
    for m in re.finditer(r'^def macro_(\d+) : MacroRule := (⟨.*⟩)$',src,re.M):
        v=parse_value(m.group(2),words)[1]
        q1,d1,lin,rin,q2,d2,lout,rout=v
        macros[int(m.group(1))]=(q1,d1,tuple(lin),tuple(rin),q2,d2,[(tuple(w),n) for w,n in lout],[(tuple(w),n) for w,n in rout])
    scans={}
    for m in re.finditer(r'^def scan_(\d+) : Scan:=(⟨.*⟩)$',src,re.M):
        q,d,a,b,c=parse_value(m.group(2),words)[1]; scans[int(m.group(1))]=(q,d,tuple(a),tuple(b),tuple(c))
    cfgs={}
    for m in re.finditer(r'^def cfg_(\d+) : RMConfig := (⟨.*?⟩)\n(?=\S)',src,re.M|re.S):
        l,r,q,d=parse_value(m.group(2),words)[1]; cfgs[int(m.group(1))]=([(tuple(w),n) for w,n in l],[(tuple(w),n) for w,n in r],q,d)
    chunks={}
    for m in re.finditer(r'^theorem chunk_(\d+)_step .*?\n  step_chunk (\[.*?\n    \]) \(by',src,re.M|re.S):
        chunks[int(m.group(1))]=parse_value(m.group(2),words)
    return words,macros,scans,cfgs,chunks
if __name__=='__main__':
    import sys
    w,m,s,c,ch=load(sys.argv[1])
    print(len(w),len(m),len(s),len(c),len(ch)); print(m[96]); print(s[12]); print(c[0]); print(ch[0][:3])
