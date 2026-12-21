# Parse DeepMind's Lean certificate file into Python data.
import re
import os as _os
_here=_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),"dm.lean")
SRC=_here if _os.path.exists(_here) else "/tmp/cryptids/BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean"
ST={'A':0,'B':1,'C':2,'D':3,'E':4,'F':5}
def lean2py(s, words):
    s=s.replace('⟨','(').replace('⟩',')')
    s=re.sub(r'\.(left|right)\b',lambda m:"'"+m.group(1)[0].upper()+"'",s)
    s=re.sub(r'\.(m\d+|s\d+|D\d+)\b',lambda m:"'"+m.group(1)+"'",s)
    s=re.sub(r'\bw(\d+)\b',lambda m:'W_['+m.group(1)+']',s)
    s=re.sub(r'\b([IOABCDEF])\b',lambda m:{'I':'1','O':'0'}.get(m.group(1),str(ST.get(m.group(1),0))),s)
    return s
def tup(x):
    if isinstance(x,list): return [tup(y) for y in x]
    return x
def load():
    L=open(SRC).read()
    words={}
    for m in re.finditer(r'abbrev w(\d+) : List \(Fin 2\) := (\[[IO,]*\])',L):
        words[int(m.group(1))]=tuple(int(c=='I') for c in re.findall('[IO]',m.group(2)))
    W_=words
    def ev(s):
        return eval(lean2py(s,words),{'W_':W_})
    macros={}
    for m in re.finditer(r'def macro_(\d+) : MacroRule := (⟨.*⟩)\n',L):
        q1,d1,lin,rin,q2,d2,lout,rout=ev(m.group(2))
        macros['m'+m.group(1)]=(q1,d1,tuple(lin),tuple(rin),q2,d2,[(tuple(w),n) for w,n in lout],[(tuple(w),n) for w,n in rout])
    scans={}
    for m in re.finditer(r'def scan_(\d+) : Scan:=(⟨.*⟩)\n',L):
        q,d,si,so,ctx=ev(m.group(2))
        scans['s'+m.group(1)]=(q,d,tuple(si),tuple(so),tuple(ctx))
    cfgs={}
    for m in re.finditer(r'def cfg_(\d+) : RMConfig := (⟨.*?⟩)\n(?=def|theorem|abbrev|@)',L,re.S):
        l,r,q,d=ev(m.group(2))
        cfgs[int(m.group(1))]=([(tuple(w),n) for w,n in l],[(tuple(w),n) for w,n in r],q,d)
    chunks={}
    for m in re.finditer(r'theorem chunk_(\d+)_step : .*?\n  step_chunk \[\n(.*?)\n    \] \(by decide',L,re.S):
        body=m.group(2)
        chunks[int(m.group(1))]=parse_cmds(body,ev)
    return words,macros,scans,cfgs,chunks
def parse_cmds(body,ev):
    # split top-level on lines starting with '    .'
    items=re.split(r',\n    (?=\.)', body.strip().rstrip(','))
    cmds=[]
    for it in items:
        it=it.strip().rstrip(',')
        if it.startswith('.ms2 '):
            mm=re.match(r'\.ms2 \.(s\d+) \.(s\d+) (.*)$',it,re.S); cmds.append(('ms2',mm.group(1),mm.group(2),ev(mm.group(3))))
        elif it.startswith('.ms '):
            cmds.append(('ms',ev(it[4:])))
        elif it.startswith('.s2 '):
            mm=re.match(r'\.s2 \.(s\d+) \.(s\d+) (.*)$',it,re.S); cmds.append(('s2',mm.group(1),mm.group(2),ev(mm.group(3))))
        elif it.startswith('.s '):
            mm=re.match(r'\.s \.(s\d+) (\d+)$',it,re.S); cmds.append(('s',mm.group(1),int(mm.group(2))))
        elif it.startswith('.m '):
            cmds.append(('m',it[3:].strip()[1:]))
        elif it.startswith('.b '):
            mm=re.match(r'\.b (\d+) (.*)$',it,re.S); cmds.append(('b',int(mm.group(1)),ev(mm.group(2))))
        else: raise Exception("cmd? "+it[:80])
    return cmds
if __name__=="__main__":
    w,m,s,c,ch=load()
    print(len(w),len(m),len(s),len(c),len(ch), sum(len(x) for x in ch.values()))
    print(ch[0][:12])
